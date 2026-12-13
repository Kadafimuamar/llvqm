import LLVQM.Lowering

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
  | exactGate (name : String) (angles : List IR.Angle) (args : List Ref)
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
  namedBits : Nat := 0
  outputs : Array Nat := #[]

/-- Charge before materializing registers. Both arms, barrier operands and
output projections share the same budget as top-level instructions. -/
private structure ExpansionState where
  remaining : Nat
  exactCalls : Option (Array IR.Call) := none

private abbrev Expansion := StateT ExpansionState (Except String)

private def reserve (cost : Nat) : Expansion Unit := do
  let state ← get
  if cost > state.remaining then
    throw s!"OpenQASM expansion limit exceeded (need {cost}, {state.remaining} left)"
  set { state with remaining := state.remaining - cost }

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
  | .bit => return { env with names, results := base + n, namedBits := env.namedBits + n }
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

private def resolveGate (name : String) (args : List α) (halfPi : α) :
    Except String (Gate × List α) := do
  match name with
  | "CX" => return (.cx, args)
  | "phase" | "u1" => return (.p, args)
  | "cphase" => return (.cp, args)
  | "u2" => return (.u3, halfPi :: args)
  | _ =>
    let some g := Gate.all.find? (·.name == name) | throw s!"unsupported gate '{name}'"
    return (g, args)

private def Env.expandGate (env : Env) (name : String) (args : List α) (refs : List Ref)
    (halfPi : α) (half negativeHalf : α → α) (isZero : α → Bool)
    (make : Gate → List α → List Nat → β) : Expansion (List β) := do
  let (g, angles) ← resolveGate name args halfPi
  if angles.length != g.parameters || refs.length != g.arity then
    throw s!"wrong number of angles or wires for {name}"
  let ops ← refs.mapM (env.resolve · true)
  let widths := ops.filterMap (·.width)
  let n := widths.headD 1
  unless widths.all (· == n) do throw s!"incompatible register widths for {name}"
  -- OpenQASM U includes exp(iθ/2). stdgates u3 (and u2 via u3)
  -- adds exp(-i(θ+φ+λ)/2). LLQ U uses the zero-phase convention.
  let (gate, offsets) := match g, angles with
    | .u, [theta, _, _] => (Gate.u, [half theta])
    | .u3, [_, phi, lam] => (Gate.u, [negativeHalf phi, negativeHalf lam])
    | _, _ => (g, [])
  let phases := (offsets.filter (!isZero ·)).map fun a => make .gphase [a] []
  reserve (n * (phases.length + 1))
  return (List.range n).flatMap fun i =>
    let wires := ops.map fun (o : Operand) => if o.width.isSome then o.base + i else o.base
    phases ++ [make gate angles wires]

private def scaleAngle (k : Rat) (a : IR.Angle) : IR.Angle :=
  a.map fun term => { term with factor := term.factor * k }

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
    if (← get).exactCalls.isSome then throw "expected exact OpenQASM angles"
    env.expandGate name args refs 1.5707963267948966 (· / 2) (fun a => -a / 2) (· == 0) .gate
  | .exactGate name args refs =>
    let calls ← env.expandGate name args refs [⟨1/2, "pi"⟩] (scaleAngle (1/2))
      (scaleAngle (-1/2)) (List.all · (·.factor == 0)) IR.Call.mk
    let state ← get
    let some previous := state.exactCalls | throw "exact OpenQASM requires an LLQ target"
    set { state with exactCalls := some (previous ++ calls.toArray) }
    -- Validate the same wire and instruction skeleton as a machine import.
    -- Only toExactIR can consume this skeleton, and it restores the exact calls.
    return calls.map fun c => .gate c.gate (List.replicate c.args.length 0) c.wires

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
  let outputs ←
    if suppress then pure []
    else if env.outputs.isEmpty then do
      let written := (writtenResults body).filter (!scratch.contains ·)
      unless written.length == env.namedBits do
        throw "LLVQM IR 1 requires a measurement for every implicit OpenQASM output bit"
      pure written
    else pure (env.outputs.toList.map fun r => projection.getD r r)
  -- Drop trailing, copy-only aliases from the machine result storage.
  let mut results := env.results
  if !projection.isEmpty then
    let written := Std.TreeSet.ofList (writtenResults body)
    for _ in [:projection.size] do
      if !projection.contains (results - 1) || written.contains (results - 1) then break
      results := results - 1
  return ← Circuit.validate ⟨env.qubits, results, body, outputs⟩

def defaultExpansionLimit : Nat := defaultIRImportLimit

def Program.lowerWithLimit (p : Program) (limit : Nat) : Except String LLVQM.Program :=
  p.expand.run' ⟨limit, none⟩

def Program.lower (p : Program) : Except String LLVQM.Program :=
  p.lowerWithLimit defaultExpansionLimit

def Program.toExactIR (p : Program) : Except String IR.Module := do
  let (machine, state) ← p.expand.run ⟨defaultExpansionLimit, some #[]⟩
  let m ← machine.toIR
  let some calls := state.exactCalls | throw "missing exact OpenQASM calls"
  unless calls.size == m.program.code.length do throw "inconsistent exact OpenQASM gate trace"
  { m.program with code := calls.toList : IR.Program }.validate

private def wire (i : Nat) : Ref := ⟨"q", some i⟩
private def slot (i : Nat) : Ref := ⟨"c", some i⟩

private def encodeGate (g : Gate) (angles : List Float) (qs : List Ref) : Statement :=
  .action (.gate g.name angles qs)

private def encodeStmt : Instruction → Except String (List Statement)
  | .op (.gate g args qs) =>
    let refs := qs.map wire
    match g, args with
    | .u, [theta, phi, lam] | .u3, [theta, phi, lam] =>
      -- In application order, P(λ), Ry(θ), P(φ) implements LLQ U.
      let phases := if g == .u3 then
          (args.filter (· != 0)).map fun a => encodeGate .gphase [-a / 2] []
        else []
      .ok (phases ++ [encodeGate .p [lam] refs, encodeGate .ry [theta] refs,
                      encodeGate .p [phi] refs])
    | _, _ => .ok [encodeGate g args refs]
  | .measure q r => .ok [.measure (wire q) (some (slot r))]
  | _ => .error "unexpected instruction in LLQ lowering"

end LLVQM.OpenQASM

namespace LLVQM.IR

/-- Emit the canonical registers for a checked LLQ module. Lowering assigns
    every terminal measurement a result slot in public readout order. -/
def Module.toOpenQASM (m : Module) (bindings : Bindings := []) :
    Except String OpenQASM.Program := do
  let c := (← m.lower bindings).circuit
  let qubits := if c.qubits == 0 then [] else [OpenQASM.Statement.declare .qubit "q" (some c.qubits)]
  let bits := if c.results == 0 then [] else [OpenQASM.Statement.declare .bit "c" (some c.results)]
  let code ← c.code.mapM OpenQASM.encodeStmt
  let encoded : OpenQASM.Program := ⟨qubits ++ bits ++ code.flatten⟩
  (← encoded.lower).circuit.checkIRExpansion
  return encoded

end LLVQM.IR
