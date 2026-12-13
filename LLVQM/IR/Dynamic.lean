import LLVQM.IR.Diagnostics
import LLVQM.Lowering

/-! The ordered, single-level control flow of LLQ 3. The unitary projection
    shares the declaration and gate checker of LLQ 1 and 2. -/
namespace LLVQM.IR.Dynamic

inductive Action (gate wire : Type) where
  | gate (call : gate)
  | reset (target : wire)
  | barrier (targets : List wire)
  deriving Repr, DecidableEq

inductive Instruction (gate wire : Type) where
  | action (op : Action gate wire)
  | measure (target : wire)
  | branch (result : Nat) (onOne onZero : List (Action gate wire))
  deriving Repr, DecidableEq

def Action.mapM [Monad m] (f : α → m β) (w : ι → m κ) :
    Action α ι → m (Action β κ)
  | .gate call => .gate <$> f call
  | .reset q => .reset <$> w q
  | .barrier qs => .barrier <$> qs.mapM w

def Instruction.mapM [Monad m] (f : α → m β) (w : ι → m κ) :
    Instruction α ι → m (Instruction β κ)
  | .action op => .action <$> op.mapM f w
  | .measure q => .measure <$> w q
  | .branch r yes no => do
    return .branch r (← yes.mapM (Action.mapM f w)) (← no.mapM (Action.mapM f w))

private def Action.call? : Action α ι → Option α
  | .gate call => some call
  | _ => none

def Instruction.calls : Instruction α ι → List α
  | .action op => op.call?.toList
  | .measure _ => []
  | .branch _ yes no => yes.filterMap Action.call? ++ no.filterMap Action.call?

structure Program where
  header : IR.Program := {}
  code : List (Instruction Call Nat) := []
  outputs : List OutputRegister := []
  deriving Repr, DecidableEq

def Program.gateProjection (p : Program) : IR.Program :=
  { p.header with code := p.code.flatMap Instruction.calls }

def Program.publicSlots (p : Program) : List Nat := p.outputs.flatMap (·.slots)

private def Action.tokens (wire : Nat → String) : Action Call Nat → List String
  | .gate call => call.tokens wire
  | .reset q => ["reset", wire q]
  | .barrier qs => "barrier" :: qs.map wire

def Program.render (p : Program) : String := Id.run do
  let names := p.header.qubits.toArray
  let wire := fun i => names[i]?.getD "?"
  let mut rows := #[]
  let mut count := 0
  for inst in p.code do
    match inst with
    | .action op => rows := rows.push (op.tokens wire)
    | .measure q =>
      rows := rows.push ["measure", wire q, toString count]
      count := count + 1
    | .branch r yes no =>
      rows := rows.push ["if", toString r]
      rows := rows ++ (yes.map (Action.tokens wire)).toArray
      unless no.isEmpty do
        rows := (rows.push ["else"]) ++ (no.map (Action.tokens wire)).toArray
      rows := rows.push ["end"]
  rows := rows.push ["readout"]
  for r in p.outputs do
    rows := rows.push (["output", r.name, r.shape] ++ r.slots.map toString)
  let header := String.intercalate "\n" ((p.header.render.splitOn "\n").drop 1)
  return "llq 3\n" ++ header ++
    String.intercalate "\n" (rows.toList.map (String.intercalate " ")) ++ "\n"

def isSource (s : String) : Bool := Id.run do
  for line in s.split '\n' do
    let tokens := fields line.toString
    unless tokens.isEmpty do return tokens == ["llq", "3"]
  return false

private structure ArmPair where
  result : Nat
  onOne : Array (Action Unit String) := #[]
  onZero : Array (Action Unit String) := #[]
  inElse : Bool := false

private def readOutput (n : Nat) (count : Nat) (seen : Std.TreeSet String)
    (name shape : String) (slots : List String) : Except Diagnostic OutputRegister := do
  let some width := parseWidth shape | throw ⟨n, s!"invalid output type: {shape}"⟩
  let some indices := slots.mapM String.toNat? | throw ⟨n, "invalid output result"⟩
  unless ident name && !seen.contains name && width.getD 1 != 0 && indices.length == width.getD 1 do
    throw ⟨n, s!"invalid output name, width or result count: {name}"⟩
  unless indices.all (· < count) do throw ⟨n, s!"output reads an unmeasured result: {name}"⟩
  return ⟨name, width, indices⟩

private def numberedRows (source : String) : List (List String × Nat) :=
  (source.splitOn "\n").zipIdx 1 |>.filterMap fun (line, n) =>
    let ts := fields line
    if ts.isEmpty then none else some (ts, n)

def read (source : String) : Except Diagnostic Program := do
  let (["llq", "3"], start) :: rows := numberedRows source |
    throw ⟨1, "expected llq 3"⟩
  let mut gateRows := #[]
  let mut code := #[]
  let mut wireRefs : Array (List String × Nat) := #[]
  let mut emptyBarrier : Option Nat := none
  let mut branch : Option ArmPair := none
  let mut body := false
  let mut measured := 0
  let mut readout := false
  let mut outputs := #[]
  let mut names : Std.TreeSet String := {}
  for (ts, n) in rows do
    if readout then
      let "output" :: name :: shape :: slots := ts | throw ⟨n, "expected an output declaration"⟩
      outputs := outputs.push (← readOutput n measured names name shape slots)
      names := names.insert name
      continue
    let (op, wires) ← match ts with
      | "gate" :: _ :: _ =>
        gateRows := gateRows.push (ts, n)
        pure (.gate (), [])
      | ["reset", q] => pure (.reset q, [q])
      | "barrier" :: qs =>
        if qs.isEmpty then emptyBarrier := some n
        pure (.barrier qs, qs)
      | _ =>
        match ts with
        | ["measure", q, slot] =>
          if branch.isSome then throw ⟨n, "measurement inside a branch is unsupported"⟩
          unless slot.toNat? == some measured do
            throw ⟨n, s!"expected fresh measurement result {measured}"⟩
          wireRefs := wireRefs.push ([q], n)
          code := code.push (.measure q)
          measured := measured + 1
          body := true
        | ["if", slot] =>
          if branch.isSome then throw ⟨n, "nested branches are unsupported"⟩
          let some result := slot.toNat? | throw ⟨n, "expected a measurement result index"⟩
          unless result < measured do throw ⟨n, "branch reads an unmeasured result"⟩
          branch := some { result }
          body := true
        | ["else"] =>
          let some arms := branch | throw ⟨n, "else outside a branch"⟩
          if arms.inElse then throw ⟨n, "duplicate else"⟩
          branch := some { arms with inElse := true }
        | ["end"] =>
          let some arms := branch | throw ⟨n, "end outside a branch"⟩
          code := code.push (.branch arms.result arms.onOne.toList arms.onZero.toList)
          branch := none
        | ["readout"] =>
          if branch.isSome then throw ⟨n, "unterminated branch before readout"⟩
          readout := true
        | _ =>
          let declaration := match decode ts with
            | some (.theory ..) | some (.use ..) | some (.op ..) | some (.law ..)
            | some (.bind ..) | some (.angle ..) | some (.qubit ..) => true
            | _ => false
          unless !body && declaration do
            throw ⟨n, s!"invalid statement: {String.intercalate " " ts}"⟩
          gateRows := gateRows.push (ts, n)
        continue
    body := true
    wireRefs := wireRefs.push (wires, n)
    if let some arms := branch then
      branch := some (if arms.inElse then { arms with onZero := arms.onZero.push op }
        else { arms with onOne := arms.onOne.push op })
    else code := code.push (.action op)
  let last := (rows.getLast?.map Prod.snd).getD start
  if branch.isSome then throw ⟨last, "unterminated branch"⟩
  unless readout do throw ⟨last, "llq 3 requires a readout section"⟩
  let projection := "llq 1\n" ++
    String.intercalate "\n" (gateRows.toList.map fun (ts, _) => String.intercalate " " ts)
  let p ← (readWithDiagnostics projection).mapError fun error =>
    ⟨(gateRows[error.line - 2]?.map Prod.snd).getD start, error.message⟩
  if let some n := emptyBarrier then
    unless p.qubits.isEmpty do throw ⟨n, "a barrier must name its wires"⟩
  let addresses := Std.TreeMap.ofList (p.qubits.zipIdx)
  for (qs, n) in wireRefs do
    if let some q := qs.find? (!addresses.contains ·) then throw ⟨n, s!"unknown wire: {q}"⟩
    unless (Std.TreeSet.ofList qs).size == qs.length do throw ⟨n, "duplicate barrier operand"⟩
  let nextGate : StateT (List Call) (Except Diagnostic) Call := do
    let call :: remaining ← get | throw ⟨start, "inconsistent gate projection"⟩
    set remaining
    return call
  let resolve q : StateT (List Call) (Except Diagnostic) Nat := do
    let some i := addresses[q]? | throw ⟨start, s!"unknown wire: {q}"⟩
    return i
  let (resolved, rest) ← (code.toList.mapM (Instruction.mapM (fun _ => nextGate) resolve)).run p.code
  unless rest.isEmpty do throw ⟨start, "inconsistent gate projection"⟩
  return { header := { p with code := [] }, code := resolved, outputs := outputs.toList }

structure Module where
  program : Program
  checked : read program.render = .ok program

def Program.validate (p : Program) : Except Diagnostic Module :=
  match h : read p.render with
  | .error msg => .error msg
  | .ok q =>
    if e : q = p then .ok ⟨p, h.trans (congrArg Except.ok e)⟩
    else .error ⟨1, "llq 3 cannot encode this program without changing it"⟩

def Module.parse (source : String) : Except Diagnostic Module := read source >>= Program.validate

def Module.render (m : Module) : String := m.program.render

@[simp] theorem Module.read_render (m : Module) : read m.render = .ok m.program := m.checked

def Diagnostic.text (d : Diagnostic) : String := s!"line {d.line}: {d.message}"

def Module.gates (m : Module) : Except String IR.Module := m.program.gateProjection.validate

/-- Replace gate calls in execution order, visiting the true arm before the false arm. -/
def Program.mapCalls (p : Program) (calls : List α) : Except String (List (Instruction α Nat)) := do
  let next : StateT (List α) (Except String) α := do
    let x :: xs ← get | throw "inconsistent gate trace"
    set xs
    return x
  let (code, remaining) ← (p.code.mapM (Instruction.mapM (fun _ => next) pure)).run calls
  unless remaining.isEmpty do throw "inconsistent gate trace"
  return code


def Action.toMachine : Action LLVQM.Operation Nat → LLVQM.Operation
  | .gate call => call
  | .reset q => .reset q
  | .barrier qs => .barrier qs

/-- Lower the flat gate projection using the existing angle and coefficient
    checks, then restore each gate to its position and branch arm. -/
def Module.lower (m : Module) (bindings : Bindings := []) : Except String LLVQM.Program := do
  let gates ← m.gates
  let lowered ← gates.lower bindings
  let calls := lowered.circuit.code.filterMap fun
    | .op op => some op
    | _ => none
  let body ← m.program.mapCalls calls
  let mut code := #[]
  let mut results := 0
  for inst in body do
    match inst with
    | .action op => code := code.push (.op op.toMachine)
    | .measure q =>
      code := code.push (.measure q results)
      results := results + 1
    | .branch r yes no =>
      code := code.push (.branch r (yes.map Action.toMachine) (no.map Action.toMachine))
  Circuit.validate ⟨m.program.header.qubits.length, results, code.toList, m.program.publicSlots⟩

private def readAction (exact : Bool) : LLVQM.Operation →
    StateT (List Call) (Except String) (Action Call Nat)
  | .reset q => pure (.reset q)
  | .barrier qs => pure (.barrier qs)
  | .gate g args qs => do
    if !exact then return .gate (Call.ofMachine g args qs)
    let c :: rest ← get | throw "incomplete exact gate trace"
    unless c.gate == g && c.wires == qs && c.args.length == args.length do
      throw "inconsistent exact gate trace"
    set rest
    return .gate c

private def actionCost : LLVQM.Operation → Nat
  | .barrier qs => 1 + qs.length
  | _ => 1

def fromMachine (p : LLVQM.Program) (registers : List (String × Option Nat))
    (exact : Option (Array Call) := none) (limit : Nat := defaultIRImportLimit) :
    Except String Module := do
  let c := p.circuit
  let cost := c.code.foldl (fun n inst => n + match inst with
    | .op op => actionCost op
    | .measure .. => 2
    | .branch _ yes no => 1 + (yes.map actionCost).sum + (no.map actionCost).sum) c.qubits
  if cost > limit then throw "LLVQM IR expansion limit exceeded"
  if c.outputs.length > limit then throw "LLVQM IR output expansion limit exceeded"
  let ((code, memory), remaining) ← (do
    let mut code := #[]
    let mut memory : Std.TreeMap Nat Nat := {}
    let mut results := 0
    for inst in c.code do
      match inst with
      | .op op => code := code.push (.action (← readAction exact.isSome op))
      | .measure q r =>
        code := code.push (.measure q)
        memory := memory.insert r results
        results := results + 1
      | .branch r yes no =>
        let some result := memory[r]? | throw "branch reads an unmeasured result"
        code := code.push (.branch result (← yes.mapM (readAction exact.isSome))
          (← no.mapM (readAction exact.isSome)))
    pure (code, memory) : StateT (List Call) (Except String) _).run (exact.getD #[]).toList
  unless remaining.isEmpty do throw "inconsistent exact gate trace"
  let mut slots ← c.outputs.mapM fun r => do
    let some slot := memory[r]? | throw "output reads an unmeasured result"
    return slot
  let mut outputs := #[]
  for (name, width) in registers do
    let (refs, rest) := slots.splitAt (width.getD 1)
    outputs := outputs.push ⟨name, width, refs⟩
    slots := rest
  unless slots.isEmpty do throw "inconsistent output registers"
  let header : IR.Program := { qubits := (List.range c.qubits).map fun i => s!"q{i}" }
  { header, code := code.toList, outputs := outputs.toList : Program }.validate.mapError Diagnostic.text

/-- A branch, reset, barrier or a unitary after a measurement requires ordered IR.
    Terminal repetitions alone can still use the OpenQASM static projection. -/
def needsOrdered (c : Circuit) : Bool := Id.run do
  let mut measured := false
  for inst in c.code do
    match inst with
    | .measure .. => measured := true
    | .op (.gate ..) => if measured then return true
    | _ => return true
  return false

/-- Static public APIs keep their original proof-bearing type. Format adapters
    use this variant when they accept both checked representations. -/
inductive CheckedInput where
  | static (m : IR.Module)
  | dynamic (m : Module)

private def Program.terminalProjection (p : Program) : Option IR.Program := do
  let mut measured := #[]
  let mut wires : Std.TreeSet Nat := {}
  for inst in p.code do
    match inst with
    | .action (.gate _) => unless measured.isEmpty do failure
    | .measure q =>
      if wires.contains q then failure
      wires := wires.insert q
      measured := measured.push q
    | _ => failure
  let unitary := p.gateProjection
  let readout := if measured.isEmpty then none else some p.outputs.reverse
  return { unitary with outputs := measured.toList, readout }

/-- Normalize an explicitly ordered file to a static form when its instructions
    already fit that form without changing their execution order or readout. -/
def CheckedInput.ofOrdered (m : Module) : Except String CheckedInput := do
  match m.program.terminalProjection with
  | some p => return .static (← p.validate)
  | none => return .dynamic m

def CheckedInput.render : CheckedInput → String
  | .static m => m.render
  | .dynamic m => m.render

end LLVQM.IR.Dynamic
