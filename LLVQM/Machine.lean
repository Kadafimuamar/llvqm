import Std

/-! LLVQM is a statically allocated, gate-based machine. Addresses are zero-based
and qubit and result addresses live in separate spaces. -/

namespace LLVQM

inductive Gate where
  | id | x | y | z | h | s | sdg | t | tdg | sx
  | rx | ry | rz | p | u | u3 | gphase
  | cx | cy | cz | ch | swap | crx | cry | crz | cp | cu | ccx | cswap
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Gate

def all : List Gate :=
  [.id, .x, .y, .z, .h, .s, .sdg, .t, .tdg, .sx, .rx, .ry, .rz, .p, .u, .u3, .gphase,
   .cx, .cy, .cz, .ch, .swap, .crx, .cry, .crz, .cp, .cu, .ccx, .cswap]

def arity : Gate → Nat
  | .gphase => 0
  | .cx | .cy | .cz | .ch | .swap | .crx | .cry | .crz | .cp | .cu => 2
  | .ccx | .cswap => 3
  | _ => 1

def parameters : Gate → Nat
  | .rx | .ry | .rz | .p | .gphase | .crx | .cry | .crz | .cp => 1
  | .u | .u3 => 3
  | .cu => 4
  | _ => 0

def name : Gate → String
  | .id => "id" | .x => "x" | .y => "y" | .z => "z" | .h => "h"
  | .s => "s" | .sdg => "sdg" | .t => "t" | .tdg => "tdg" | .sx => "sx"
  | .rx => "rx" | .ry => "ry" | .rz => "rz" | .p => "p" | .u => "U"
  | .u3 => "u3" | .gphase => "gphase" | .cx => "cx" | .cy => "cy" | .cz => "cz"
  | .ch => "ch" | .swap => "swap" | .crx => "crx" | .cry => "cry"
  | .crz => "crz" | .cp => "cp" | .cu => "cu" | .ccx => "ccx" | .cswap => "cswap"

end Gate

/-- Angles are finite binary64 radians. Multi-qubit gates take controls first.
A barrier fences the indicated wires together. -/
inductive Operation where
  | gate (g : Gate) (angles : List Float) (wires : List Nat)
  | reset (wire : Nat)
  | barrier (wires : List Nat)
  deriving Repr, BEq, Inhabited

/-- A branch samples its condition once. Neither arm can write classical memory. -/
inductive Instruction where
  | op (operation : Operation)
  | measure (wire result : Nat)
  | branch (result : Nat) (onOne onZero : List Operation)
  deriving Repr, BEq, Inhabited

structure Circuit where
  qubits : Nat
  results : Nat
  code : List Instruction
  outputs : List Nat
  deriving Repr, BEq, Inhabited

/-- The default readout is the final value of each written slot, in address order. -/
def writtenResults (code : List Instruction) : List Nat :=
  let slots := code.filterMap fun
    | .measure _ r => some r
    | _ => none
  (Std.TreeSet.ofList slots).toList

private def checkWire (count q : Nat) : Except String Unit := do
  if q ≥ count then throw s!"qubit {q} out of range (size {count})"

private def Operation.check (count : Nat) (op : Operation) : Except String Unit := do
  let wires ← match op with
    | .gate g args qs => do
      if args.length != g.parameters || qs.length != g.arity then
        throw s!"{g.name} expects {g.parameters} angle(s) and {g.arity} qubit(s)"
      unless args.all Float.isFinite do throw s!"non-finite angle for {g.name}"
      pure qs
    | .reset q => pure [q]
    | .barrier qs => do
      if qs.isEmpty && count > 0 then throw "a barrier must name its wires"
      pure qs
  for q in wires do checkWire count q
  -- Tree operations reduce in the kernel, so concrete gate lists can
  -- carry a validation proof by reflexivity without native evaluation.
  if (Std.TreeSet.ofList wires).size != wires.length then
    throw s!"duplicate qubit in operands {wires}"

def Circuit.check (c : Circuit) : Except String Unit := do
  if c.qubits ≥ 2^64 || c.results ≥ 2^64 then throw "resource count exceeds 64 bits"
  let mut written : Std.TreeSet Nat := {}
  for i in c.code do
    match i with
    | .op op => op.check c.qubits
    | .measure q r =>
      checkWire c.qubits q
      if r ≥ c.results then throw s!"result {r} out of range (size {c.results})"
      written := written.insert r
    | .branch r yes no =>
      unless written.contains r do throw s!"branch reads unwritten result {r}"
      for op in yes ++ no do op.check c.qubits
  for r in c.outputs do
    unless written.contains r do throw s!"output reads unwritten result {r}"

/-- Only checked circuits may be executed or passed to an encoder. -/
structure Program where
  circuit : Circuit
  valid : circuit.check = .ok ()
  deriving Repr

def Circuit.validate (c : Circuit) : Except String Program :=
  match h : c.check with
  | .ok () => .ok ⟨c, h⟩
  | .error e => .error e

@[simp] theorem Program.validate (p : Program) : p.circuit.validate = .ok p := by
  unfold Circuit.validate
  split
  · rfl
  · rename_i e h
    rw [p.valid] at h
    contradiction

/-- A backend supplies zero-state allocation, gate/reset/fence execution, and
Z measurement with state update. The state can include a random source or a trace. -/
structure Machine (σ : Type) where
  init : Nat → σ
  apply : σ → Operation → σ
  measure : σ → Nat → σ × Bool

namespace Machine

structure State (σ : Type) where
  device : σ
  bits : Nat → Bool

variable {σ : Type} (m : Machine σ)

def step (s : State σ) : Instruction → State σ
  | .op op => { s with device := m.apply s.device op }
  | .measure q r =>
    let (device, value) := m.measure s.device q
    ⟨device, fun i => if i = r then value else s.bits i⟩
  | .branch r yes no =>
    { s with device := (if s.bits r then yes else no).foldl m.apply s.device }

def execute (s : State σ) (code : List Instruction) : State σ :=
  code.foldl m.step s

def run (p : Program) : σ × List Bool :=
  let s := m.execute ⟨m.init p.circuit.qubits, fun _ => false⟩ p.circuit.code
  (s.device, p.circuit.outputs.map s.bits)

theorem execute_append (s : State σ) (a b : List Instruction) :
    m.execute s (a ++ b) = m.execute (m.execute s a) b :=
  List.foldl_append

@[simp] theorem read_after_measure (s : State σ) (q r : Nat) :
    (m.step s (.measure q r)).bits r = (m.measure s.device q).2 := by
  simp [step]

end Machine
end LLVQM
