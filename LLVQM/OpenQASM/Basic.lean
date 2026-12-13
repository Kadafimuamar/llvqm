import LLVQM.IR.Dynamic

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

/-- Names shared by the supported reader and the public output interface. -/
def isOutputIdentifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_') &&
    !(["OPENQASM", "include", "defcalgrammar", "def", "cal", "defcal", "gate", "extern", "box",
       "let", "break", "continue", "if", "else", "end", "return", "for", "while", "in", "switch",
       "case", "default", "pragma", "input", "output", "const", "readonly", "mutable",
       "qreg", "qubit", "creg", "bool", "bit", "int", "uint", "float", "angle", "complex", "array",
       "void", "duration", "stretch", "gphase", "inv", "pow", "ctrl", "negctrl", "durationof",
       "delay", "reset", "measure", "barrier", "true", "false", "im", "U", "pi", "tau", "euler",
       "arccos", "arcsin", "arctan", "ceiling", "cos", "exp", "floor", "log", "mod", "popcount",
       "rotl", "rotr", "sin", "sqrt", "tan"].contains name)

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
  localRegisters : Array (String × Option Nat) := #[]
  publicRegisters : Array (String × Option Nat) := #[]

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
  if kind == .output && !isOutputIdentifier name then
    throw s!"invalid OpenQASM public output name '{name}'"
  let n := size.getD 1
  if n == 0 then throw s!"empty register '{name}'"
  if env.names.contains name then throw s!"duplicate declaration '{name}'"
  let base := if kind == .qubit then env.qubits else env.results
  if base + n ≥ 2^64 then throw "resource count exceeds 64 bits"
  let names := env.names.insert name ⟨kind, base, size⟩
  match kind with
  | .qubit => return { env with names, qubits := base + n }
  | .bit => return { env with
      names, results := base + n, namedBits := env.namedBits + n
      localRegisters := env.localRegisters.push (name, size) }
  | .output =>
    reserve n
    let outputs := env.outputs ++ (Array.range n).map (base + ·)
    return { env with
      names, results := base + n, outputs
      publicRegisters := env.publicRegisters.push (name, size) }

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

def resolveGate (name : String) (args : List α) (halfPi : α) :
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
  -- The 3.0.0 reference CX is ctrl @ U(π,0,π), with phase on the control.
  let legacyControlPhase := name == "CX"
  reserve (n * (phases.length + (if legacyControlPhase then 2 else 1)))
  return (List.range n).flatMap fun i =>
    let wires := ops.map fun (o : Operand) => if o.width.isSome then o.base + i else o.base
    let before := if legacyControlPhase then [make .p [halfPi] (wires.take 1)] else phases
    before ++ [make gate angles wires]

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
  if rs.width != qs.width then throw "measurement shape mismatch"
  reserve qs.size
  return (Array.range qs.size).map fun i => .measure (qs.base + i) (rs.base + i)

/-- Allocate addresses in declaration order, expand broadcasts, and check all
accesses. Unassigned measurements write to private scratch slots. Terminal
copies into output registers describe a projection of the final memory. -/
private structure Expanded where
  machine : LLVQM.Program
  registers : List (String × Option Nat)

private def Program.expand (p : Program) : Expansion Expanded := do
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
      if ds.width != rs.width then throw "output shape mismatch"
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
        throw "LLVQM requires a measurement for every implicit OpenQASM output bit"
      pure written
    else pure (env.outputs.toList.map fun r => projection.getD r r)
  -- Drop trailing, copy-only aliases from the machine result storage.
  let mut results := env.results
  if !projection.isEmpty then
    let written := Std.TreeSet.ofList (writtenResults body)
    for _ in [:projection.size] do
      if !projection.contains (results - 1) || written.contains (results - 1) then break
      results := results - 1
  let registers := if suppress then [] else if env.outputs.isEmpty then env.localRegisters.toList
    else env.publicRegisters.toList
  return ⟨← Circuit.validate ⟨env.qubits, results, body, outputs⟩, registers⟩

def defaultExpansionLimit : Nat := defaultIRImportLimit

def Program.lowerWithLimit (p : Program) (limit : Nat) : Except String LLVQM.Program :=
  Expanded.machine <$> p.expand.run' ⟨limit, none⟩

def Program.lower (p : Program) : Except String LLVQM.Program :=
  p.lowerWithLimit defaultExpansionLimit

private def Expanded.toIR (expanded : Expanded) (exact : Option (Array IR.Call)) :
    Except String IR.Module := do
  let c := expanded.machine.circuit
  c.checkIRExpansion
  let mut calls := #[]
  let mut gateCount := 0
  let mut measured := #[]
  let mut wireSlots : Std.TreeMap Nat Nat := {}
  let mut memory : Std.TreeMap Nat Nat := {}
  for inst in c.code do
    match inst with
    | .op (.gate gate args wires) =>
      unless measured.isEmpty do throw "LLVQM requires terminal measurements"
      gateCount := gateCount + 1
      if exact.isNone then calls := calls.push (IR.Call.ofMachine gate args wires)
    | .measure wire result =>
      -- Repeated Z measurements on the same wire at the end have one outcome.
      if let some slot := wireSlots[wire]? then
        memory := memory.insert result slot
      else
        let slot := measured.size
        measured := measured.push wire
        wireSlots := wireSlots.insert wire slot
        memory := memory.insert result slot
    | .branch .. => throw "LLVQM cannot express feedback"
    | .op (.reset _) => throw "LLVQM cannot express reset"
    | .op (.barrier _) => throw "LLVQM cannot express a barrier"
  let mut slots ← c.outputs.mapM fun r => do
    let some slot := memory[r]? | throw "output has no terminal measurement"
    return slot
  let mut registers := []
  for (name, width) in expanded.registers do
    let (indices, rest) := slots.splitAt (width.getD 1)
    registers := ⟨name, width, indices⟩ :: registers
    slots := rest
  unless slots.isEmpty do throw "inconsistent OpenQASM output registers"
  let gates := exact.getD calls
  unless gates.size == gateCount do throw "inconsistent exact OpenQASM gate trace"
  let readout := if measured.isEmpty && registers.isEmpty then none else some registers
  let p : IR.Program := {
    qubits := (List.range c.qubits).map fun q => s!"q{q}"
    code := gates.toList, outputs := measured.toList, readout }
  p.validate

def Program.toIR (p : Program) : Except String IR.Module := do
  (← p.expand.run' ⟨defaultExpansionLimit, none⟩).toIR none

def Program.toExactIR (p : Program) : Except String IR.Module := do
  let (expanded, state) ← p.expand.run ⟨defaultExpansionLimit, some #[]⟩
  expanded.toIR state.exactCalls

def Program.toCheckedIR (p : Program) (exact : Bool) : Except String IR.Dynamic.CheckedInput := do
  let (expanded, state) ← p.expand.run ⟨defaultExpansionLimit, if exact then some #[] else none⟩
  if IR.Dynamic.needsOrdered expanded.machine.circuit then
    return .dynamic (← IR.Dynamic.fromMachine expanded.machine expanded.registers state.exactCalls)
  return .static (← expanded.toIR state.exactCalls)

def isStandardGateName (name : String) : Bool :=
  (["CX", "phase", "cphase", "u1", "u2"] ++ (Gate.all.filter (fun g => g != .u && g != .gphase)).map
    Gate.name).contains name

def Program.standardInclude (p : Program) : Bool :=
  !p.statements.any fun
    | .declare _ name .. => isStandardGateName name
    | _ => false

def freshName (used : Std.TreeSet String) (base : String) : String := Id.run do
  if !used.contains base then return base
  for n in [:used.size + 1] do
    let name := s!"{base}_{n}"
    if !used.contains name then return name
  return base -- The loop tests more distinct names than the size of the set.

private structure Layout where
  wire : Nat → Ref
  declarations : List Statement
  readout : List Statement
  stdgates : Bool

private def layout (p : IR.Program) : Layout := Id.run do
  let outputs := p.outputRegisters
  let names := Std.TreeSet.ofList (outputs.map (·.name))
  let quantum := freshName names "q"
  let scratch := freshName (names.insert quantum) "c"
  let wire := fun i => ⟨quantum, some i⟩
  let slot := fun i => Ref.mk scratch (some i)
  let qubits := if p.qubits.isEmpty then [] else [.declare .qubit quantum (some p.qubits.length)]
  let count := p.outputs.length
  if p.readout.isNone then
    let bits := if count == 0 then [] else [.declare .bit scratch (some count)]
    return ⟨wire, qubits ++ bits, p.outputs.mapIdx (fun i q => .measure (wire q) (some (slot i))), true⟩
  let mut destinations : Array (Array Ref) := Array.replicate count #[]
  for r in outputs do
    for (i, result) in r.slots.zipIdx do
      let dest := Ref.mk r.name (r.width.map (fun _ => i))
      destinations := destinations.modify result (·.push dest)
  let localBits := if destinations.any (·.size > 1) then [.declare .bit scratch (some count)] else []
  let publicBits := outputs.map fun r => Statement.declare .output r.name r.width
  let mut measures := #[]
  let mut copies := #[]
  for (q, i) in p.outputs.zipIdx do
    let targets := destinations[i]!
    let dest := if targets.size > 1 then some (slot i) else targets[0]?
    measures := measures.push (Statement.measure (wire q) dest)
    if targets.size > 1 then
      for target in targets do copies := copies.push (Statement.copyOut target (slot i))
  return ⟨wire, qubits ++ localBits ++ publicBits, measures.toList ++ copies.toList,
          !(outputs.any (isStandardGateName ·.name))⟩

private def encodeUnitary (stdgates : Bool) (make : String → List α → List Ref → Action)
    (negativeHalf : α → α) (isZero : α → Bool) (g : Gate) (args : List α) (qs : List Ref) :
    List Action := Id.run do
  let gate := fun g args refs => make (Gate.name g) args refs
  let phases := fun angles => (angles.filter (!isZero ·)).map fun a => gate .gphase [negativeHalf a] []
  match g, args with
  | .u, [theta, phi, lam] | .u3, [theta, phi, lam] =>
    if stdgates then
      let offsets := if g == .u3 then phases args else []
      -- In application order, P(λ), Ry(θ), P(φ) implements LLQ U.
      return offsets ++ [gate .p [lam] qs, gate .ry [theta] qs, gate .p [phi] qs]
    -- Undo the built-in U phase in addition to applying LLQ u3's phase.
    let offsets := if g == .u3 then theta :: args else [theta]
    return phases offsets ++ [gate .u args qs]
  | _, _ => return [gate g args qs]

private def orderedActions (wire : Nat → Ref) (gate : α → List Action) :
    IR.Dynamic.Action α Nat → List Action
  | .gate call => gate call
  | .reset q => [.reset (wire q)]
  | .barrier qs => [.barrier (qs.map wire)]

def encodeOrdered (p : IR.Dynamic.Program) (code : List (IR.Dynamic.Instruction α Nat))
    (encode : Bool → (Nat → Ref) → α → List Action) : Program := Id.run do
  let names := Std.TreeSet.ofList (p.outputs.map (·.name))
  let quantum := freshName names "q"
  let scratch := freshName (names.insert quantum) "c"
  let wire := fun i => Ref.mk quantum (some i)
  let slot := fun i => Ref.mk scratch (some i)
  let stdgates := !p.outputs.any (isStandardGateName ·.name)
  let ops := orderedActions wire (encode stdgates wire)
  let mut count := 0
  let mut body := #[]
  for inst in code do
    match inst with
    | .action op => body := body ++ ((ops op).map Statement.action).toArray
    | .measure q =>
      body := body.push (.measure (wire q) (some (slot count)))
      count := count + 1
    | .branch r yes no => body := body.push (.branch (slot r) (yes.flatMap ops) (no.flatMap ops))
  let qubits := if p.header.qubits.isEmpty then []
    else [.declare .qubit quantum (some p.header.qubits.length)]
  let scratchBits := if count == 0 then [] else [.declare .bit scratch (some count)]
  let publicBits := p.outputs.map fun r => Statement.declare .output r.name r.width
  let copies := p.outputs.flatMap fun r => r.slots.mapIdx fun i result =>
    Statement.copyOut ⟨r.name, r.width.map (fun _ => i)⟩ (slot result)
  let noOutputs := if count != 0 && publicBits.isEmpty then [.noOutputs] else []
  return ⟨qubits ++ scratchBits ++ publicBits ++ noOutputs ++ body.toList ++ copies⟩

end LLVQM.OpenQASM

namespace LLVQM.IR

/-- Compatibility adapter for binary64 consumers. -/
def Module.encodeBinaryOpenQASM (m : Module) (bindings : Bindings := []) :
    Except String OpenQASM.Program := do
  let c := (← m.lower bindings).circuit
  let layout := OpenQASM.layout m.program
  let gates := c.code.filterMap fun
    | .op (.gate g args qs) => some (g, args, qs)
    | _ => none
  let code := gates.flatMap fun (g, args, qs) => (OpenQASM.encodeUnitary layout.stdgates
    .gate (fun a => -a / 2) (· == 0) g args (qs.map layout.wire)).map OpenQASM.Statement.action
  let encoded : OpenQASM.Program := ⟨layout.declarations ++ code ++ layout.readout⟩
  (← encoded.lower).circuit.checkIRExpansion
  return encoded

/-- Emit OpenQASM without using the binary64 lowering path. -/
def Module.encodeOpenQASM (m : Module) (bindings : Bindings := []) : Except String OpenQASM.Program := do
  let calls ← m.bindCalls bindings
  let layout := OpenQASM.layout m.program
  let code := calls.flatMap fun c => (OpenQASM.encodeUnitary layout.stdgates .exactGate
    (OpenQASM.scaleAngle (-1/2)) (List.all · (·.factor == 0)) c.gate c.args
    (c.wires.map layout.wire)).map OpenQASM.Statement.action
  let encoded : OpenQASM.Program := ⟨layout.declarations ++ code ++ layout.readout⟩
  discard encoded.toExactIR
  return encoded

end LLVQM.IR

namespace LLVQM.IR.Dynamic

def Module.encodeOpenQASM (m : Module) (bindings : Bindings := []) (binary := false) :
    Except String OpenQASM.Program := do
  let gates ← m.gates
  if binary then
    let lowered ← gates.lower bindings
    let calls := lowered.circuit.code.filterMap fun
      | .op (.gate g args qs) => some (g, args, qs)
      | _ => none
    let code ← m.program.mapCalls calls
    let encoded := OpenQASM.encodeOrdered m.program code fun stdgates wire (g, args, qs) =>
      OpenQASM.encodeUnitary stdgates .gate (fun a => -a / 2) (· == 0) g args (qs.map wire)
    discard (encoded.toCheckedIR false)
    return encoded
  let code ← m.program.mapCalls (← gates.bindCalls bindings)
  let encoded := OpenQASM.encodeOrdered m.program code fun stdgates wire c =>
    OpenQASM.encodeUnitary stdgates .exactGate (OpenQASM.scaleAngle (-1/2))
      (List.all · (·.factor == 0)) c.gate c.args (c.wires.map wire)
  discard (encoded.toCheckedIR true)
  return encoded

end LLVQM.IR.Dynamic
