import LLVQM.Machine

namespace LLVQM.OpenQASM

inductive Kind where
  | qubit | bit | output
  deriving Repr, BEq, Inhabited

/-- An unindexed operand names a scalar or a whole register. -/
structure Ref where
  name : String
  index : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Constant expressions are evaluated during parsing. -/
inductive Action where
  | gate (name : String) (angles : List Float) (args : List Ref)
  | reset (target : Ref)
  | barrier (args : List Ref)
  deriving Repr, BEq, Inhabited

inductive Statement where
  | declare (kind : Kind) (name : String) (size : Option Nat) (initial : Option Ref := none)
  | action (op : Action)
  | measure (src : Ref) (dest : Option Ref)
  | branch (bit : Ref) (onOne onZero : List Action)
  | copyOut (dest src : Ref)
  | noOutputs
  deriving Repr, BEq, Inhabited

structure Program where
  statements : List Statement
  deriving Repr, BEq, Inhabited

private structure Binding where
  kind : Kind
  base : Nat
  size : Option Nat

private structure Env where
  names : Std.TreeMap String Binding := {}
  qubits : Nat := 0
  results : Nat := 0
  outputs : Array Nat := #[]

/-- Charge before materializing registers. Both arms, barrier operands and
output projections share the same budget as top-level instructions. -/
private abbrev Expansion := StateT Nat (Except String)

private def reserve (cost : Nat) : Expansion Unit := do
  let left ← get
  if cost > left then throw s!"OpenQASM expansion limit exceeded (need {cost}, {left} left)"
  set (left - cost)

private def Env.declare (env : Env) (kind : Kind) (name : String) (size : Option Nat) :
    Expansion Env := do
  let n := size.getD 1
  if n == 0 then throw s!"empty register '{name}'"
  if env.names.contains name then throw s!"duplicate declaration '{name}'"
  let base := if kind == .qubit then env.qubits else env.results
  if base + n ≥ 2^64 then throw "resource count exceeds 64 bits"
  let names := env.names.insert name ⟨kind, base, size⟩
  match kind with
  | .qubit => return { env with names, qubits := base + n }
  | .bit => return { env with names, results := base + n }
  | .output =>
    reserve n
    let outputs := env.outputs ++ (Array.range n).map (base + ·)
    return { env with names, results := base + n, outputs }

/-- Keep register shape separate from width. A singleton register is not a scalar. -/
private structure Operand where
  base : Nat
  width : Option Nat
  kind : Kind

private def Operand.size (o : Operand) := o.width.getD 1

private def Operand.indices (o : Operand) : List Nat :=
  (List.range o.size).map (o.base + ·)

private def Env.resolve (env : Env) (r : Ref) (quantum : Bool) : Except String Operand := do
  let some b := env.names[r.name]? | throw s!"undeclared register '{r.name}'"
  if (b.kind == .qubit) != quantum then throw s!"wrong register type for '{r.name}'"
  match r.index with
  | none => return ⟨b.base, b.size, b.kind⟩
  | some i =>
    let some n := b.size | throw s!"cannot index scalar '{r.name}'"
    if i ≥ n then throw s!"{r.name}[{i}] out of range (size {n})"
    return ⟨b.base + i, none, b.kind⟩

private def resolveGate (name : String) (args : List Float) : Except String (Gate × List Float) := do
  match name with
  | "CX" => return (.cx, args)
  | "phase" | "u1" => return (.p, args)
  | "cphase" => return (.cp, args)
  -- The legacy u3 differs from U by a parameter-dependent global phase.
  | "u2" => return (.u3, 1.5707963267948966 :: args)
  | _ =>
    let some g := Gate.all.find? (·.name == name) | throw s!"unsupported gate '{name}'"
    return (g, args)

private def Env.expand (env : Env) (act : Action) : Expansion (List Operation) := do
  match act with
  | .reset ref =>
    let op ← env.resolve ref true
    reserve op.size
    return op.indices.map .reset
  | .barrier refs =>
    let wires ← refs.mapM (env.resolve · true)
    reserve (1 + if refs.isEmpty then env.qubits else (wires.map Operand.size).sum)
    return [.barrier (if refs.isEmpty then List.range env.qubits else wires.flatMap (·.indices))]
  | .gate name args refs =>
    let (g, angles) ← resolveGate name args
    if angles.length != g.parameters || refs.length != g.arity then
      throw s!"wrong number of angles or wires for {name}"
    let ops ← refs.mapM (env.resolve · true)
    let widths := ops.filterMap (·.width)
    let n := widths.headD 1
    unless widths.all (· == n) do throw s!"incompatible register widths for {name}"
    reserve n
    return (List.range n).map fun i =>
      .gate g angles (ops.map fun o => if o.width.isSome then o.base + i else o.base)

private def Env.arm (env : Env) (acts : List Action) : Expansion (List Operation) := do
  return (← acts.mapM env.expand).flatten

private def Env.measureInto (env : Env) (src dest : Ref) : Expansion (Array Instruction) := do
  let qs ← env.resolve src true
  let rs ← env.resolve dest false
  if rs.size != qs.size then throw "measurement width mismatch"
  reserve qs.size
  return (Array.range qs.size).map fun i => .measure (qs.base + i) (rs.base + i)

/-- Allocate addresses in declaration order, expand broadcasts, and check all
accesses. Unassigned measurements write to private scratch slots. Terminal
copies into output registers describe a projection of the final memory. -/
private def Program.expand (p : Program) : Expansion LLVQM.Program := do
  let mut env : Env := {}
  let mut code := #[]
  let mut scratch : Std.TreeSet Nat := {}
  let mut projection : Std.TreeMap Nat Nat := {}
  let mut suppress := false
  for stmt in p.statements do
    if !projection.isEmpty then
      unless stmt matches .copyOut .. do throw "output copies must be terminal"
    match stmt with
    | .declare k name size initial =>
      env ← env.declare k name size
      if let some src := initial then
        if k != .bit then throw "only local bit declarations can have measurement initializers"
        code := code ++ (← env.measureInto src ⟨name, none⟩)
    | .action act => code := code ++ (← env.expand act).toArray.map .op
    | .branch ref yes no =>
      let b ← env.resolve ref false
      if b.width.getD 1 != 1 then throw "condition requires a single bit"
      reserve 1
      code := code.push (.branch b.base (← env.arm yes) (← env.arm no))
    | .measure src (some dest) => code := code ++ (← env.measureInto src dest)
    | .measure src none =>
      let op ← env.resolve src true
      if env.results + op.size ≥ 2^64 then throw "resource count exceeds 64 bits"
      reserve op.size
      for q in op.indices do
        code := code.push (.measure q env.results)
        scratch := scratch.insert env.results
        env := { env with results := env.results + 1 }
    | .copyOut dest src =>
      let ds ← env.resolve dest false
      let rs ← env.resolve src false
      if ds.size != rs.size then throw "output width mismatch"
      unless ds.kind == .output && rs.kind == .bit do throw "expected local bit to output copy"
      reserve ds.size
      for i in [:ds.size] do
        if projection.contains (ds.base + i) then throw "duplicate output copy"
        projection := projection.insert (ds.base + i) (rs.base + i)
    | .noOutputs => suppress := true
  if suppress && !env.outputs.isEmpty then throw "conflicting output declarations"
  let body := code.toList
  let outputs := if suppress then [] else if env.outputs.isEmpty then
      (writtenResults body).filter (!scratch.contains ·)
    else env.outputs.toList.map fun r => projection.getD r r
  -- Drop trailing, copy-only aliases. Otherwise each QIR -> OpenQASM -> QIR
  -- conversion would allocate another register for the output projection.
  let mut results := env.results
  if !projection.isEmpty then
    let written := Std.TreeSet.ofList (writtenResults body)
    for _ in [:projection.size] do
      if !projection.contains (results - 1) || written.contains (results - 1) then break
      results := results - 1
  return ← Circuit.validate ⟨env.qubits, results, body, outputs⟩

def defaultExpansionLimit : Nat := 100000

def Program.lowerWithLimit (p : Program) (limit : Nat) : Except String LLVQM.Program :=
  p.expand.run' limit

def Program.lower (p : Program) : Except String LLVQM.Program :=
  p.lowerWithLimit defaultExpansionLimit

private def wire (i : Nat) : Ref := ⟨"q", some i⟩
private def slot (i : Nat) : Ref := ⟨"c", some i⟩

def encodeAction : Operation → Action
  | .gate g args qs => .gate g.name args (qs.map wire)
  | .reset q => .reset (wire q)
  | .barrier qs => .barrier (qs.map wire)

def encodeStmt : Instruction → Statement
  | .op op => .action (encodeAction op)
  | .measure q r => .measure (wire q) (some (slot r))
  | .branch r yes no => .branch (slot r) (yes.map encodeAction) (no.map encodeAction)

/-- Remove never-written holes without enumerating the original address space.
Validation guarantees that every branch and output refers to a written slot. -/
private def pack (c : Circuit) (written : List Nat) : Circuit := Id.run do
  if written.length == c.results then return c
  let indices := Std.TreeMap.ofList (written.mapIdx fun i r => (r, i))
  let index := fun r => indices[r]!
  let code := c.code.map fun
    | .measure q r => Instruction.measure q (index r)
    | .branch r yes no => .branch (index r) yes no
    | .op op => .op op
  return { c with results := written.length, code, outputs := c.outputs.map index }

private def encodeCircuit (c : Circuit) (project : Bool) : Program := Id.run do
  let mut decls : Array Statement := #[]
  if c.qubits > 0 then decls := decls.push (.declare .qubit "q" (some c.qubits))
  if c.results > 0 then decls := decls.push (.declare .bit "c" (some c.results))
  let mut copies := []
  if project then
    if c.outputs.isEmpty then
      decls := decls.push .noOutputs
    else
      decls := decls.push (.declare .output "out" (some c.outputs.length))
      copies := c.outputs.mapIdx fun i r => Statement.copyOut ⟨"out", some i⟩ (slot r)
  return ⟨decls.toList ++ c.code.map encodeStmt ++ copies⟩

/-- If copying every public slot would exhaust the lowering budget, route
    singly-used destinations directly into the output register. Repeated
    results still need a local slot and one copy per occurrence. -/
private def directReadout (c : Circuit) : Program := Id.run do
  let mut unique : Std.TreeMap Nat Nat := {}
  let mut repeated : Std.TreeSet Nat := {}
  for r in c.outputs, i in [:c.outputs.length] do
    if unique.contains r then repeated := repeated.insert r
    else unique := unique.insert r i
  for r in repeated do unique := unique.erase r
  -- c has already been packed, so this range is bounded by the code size.
  let localSlots := (List.range c.results).filter (!unique.contains ·)
  let indices := Std.TreeMap.ofList (localSlots.mapIdx fun i r => (r,i))
  let out := fun i => Ref.mk "out" (some i)
  let dest := fun r => match unique[r]? with
    | some i => out i
    | none => slot indices[r]!
  let mut statements := #[]
  if c.qubits > 0 then statements := statements.push (.declare .qubit "q" (some c.qubits))
  if !localSlots.isEmpty then
    statements := statements.push (.declare .bit "c" (some localSlots.length))
  statements := statements.push (.declare .output "out" (some c.outputs.length))
  for inst in c.code do
    statements := statements.push (match inst with
      | .measure q r => .measure (wire q) (some (dest r))
      | .branch r yes no => .branch (dest r) (yes.map encodeAction) (no.map encodeAction)
      | .op op => .action (encodeAction op))
  for r in c.outputs, i in [:c.outputs.length] do
    if repeated.contains r then statements := statements.push (.copyOut (out i) (dest r))
  return ⟨statements.toList⟩

/-- A register with implicit readout must have exactly the public width.
Explicit copies preserve arbitrary selections, repetitions and permutations. -/
def encodeForLimit (p : LLVQM.Program) (limit : Nat) : Program :=
  let c := p.circuit
  let written := writtenResults c.code
  let packed := pack c written
  if c.outputs == written then encodeCircuit packed false
  else if c.outputs.isEmpty then encodeCircuit packed true
  else
    let projected := encodeCircuit packed true
    match projected.lowerWithLimit limit with
    | .ok _ => projected
    | .error _ => directReadout packed

def encode (p : LLVQM.Program) : Program := encodeForLimit p defaultExpansionLimit

/-- The Qiskit importer treats u3 as U. Make the extra phase in LLVQM's
    u3 explicit. Splitting the three half-angles avoids overflowing their sum. -/
private def portableOps : Operation → List Operation
  | .gate .u3 args qs =>
    let phases := args.filterMap fun a =>
      if a == 0 then none else some (Operation.gate .gphase [-a / 2] [])
    phases ++ [.gate .u args qs]
  | op => [op]

private def portableCode : Instruction → List Instruction
  | .op op => (portableOps op).map .op
  | .branch r yes no => [.branch r (yes.flatMap portableOps) (no.flatMap portableOps)]
  | i => [i]

/-- For importers without output declarations, use compact memory and the
    returned readout indices. Keep phase corrections inside their branch. -/
def encodeWithReadout (p : LLVQM.Program) : Program × List Nat :=
  let c := pack p.circuit (writtenResults p.circuit.code)
  (encodeCircuit { c with code := c.code.flatMap portableCode } false, c.outputs)

end LLVQM.OpenQASM
