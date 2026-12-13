import LLVQM.IR.Rules

namespace LLVQM.IR.Rule

/-- The first proof template for corpus-generated rotation rules. -/
def mergeRz : Rule where
  name := "merge-rz"
  wires := ["q"]
  angles := ["a", "b"]
  requires := [.phase]
  lhs := [⟨.rz, [[⟨1, "a"⟩]], [0]⟩, ⟨.rz, [[⟨1, "b"⟩]], [0]⟩]
  rhs := [⟨.rz, [[⟨1, "a"⟩, ⟨1, "b"⟩]], [0]⟩]

structure RzPair where
  wire : Nat
  first : Angle
  second : Angle
  deriving Repr, DecidableEq

def RzPair.calls (p : RzPair) : List Call :=
  [⟨.rz, [p.first], [p.wire]⟩, ⟨.rz, [p.second], [p.wire]⟩]

def RzPair.replacement (p : RzPair) : Call := ⟨.rz, [p.first ++ p.second], [p.wire]⟩

def RzPair.detect (left right : Call) : Option { p : RzPair // p.calls = [left, right] } :=
  match left, right with
  | ⟨.rz, [a], [q]⟩, ⟨.rz, [b], [r]⟩ =>
    if h : q = r then some ⟨⟨q, a, b⟩, by subst r; rfl⟩ else none
  | _, _ => none

structure RzOperand where
  wire : Nat
  angle : Angle

def RzOperand.call (p : RzOperand) : Call := ⟨.rz, [p.angle], [p.wire]⟩

def RzOperand.detect (c : Call) : Option { p : RzOperand // p.call = c } :=
  match c with
  | ⟨.rz, [a], [q]⟩ => some ⟨⟨q, a⟩, rfl⟩
  | _ => none

/-- A run accumulates terms in reverse so adding the next operand only
    traverses that operand's terms. -/
structure RzRun where
  wire : Nat
  terms : Angle
  merged : Bool := false

def RzRun.start (p : RzOperand) : RzRun := ⟨p.wire, p.angle.reverse, false⟩

def RzRun.call (r : RzRun) : Call := ⟨.rz, [r.terms.reverse], [r.wire]⟩

def RzRun.push (r : RzRun) (angle : Angle) : RzRun :=
  { r with terms := angle.reverseAux r.terms, merged := true }

@[simp] theorem RzRun.start_call (p : RzOperand) : (RzRun.start p).call = p.call := by
  simp [start, call, RzOperand.call]

theorem RzRun.push_call (r : RzRun) (angle : Angle) :
    (r.push angle).call = (RzPair.mk r.wire r.terms.reverse angle).replacement := by
  simp only [push, call, RzPair.replacement]
  rw [show angle.reverseAux r.terms = angle.reverse ++ r.terms from List.reverseAux_eq_append]
  simp

structure RzStep where
  position : Nat
  wire : Nat
  first : Option Angle
  second : Angle
  deriving Repr, DecidableEq

structure RzScan where
  reversed : List Call := []
  length : Nat := 0
  pending : Option RzRun := none
  trace : List RzStep := []

def RzScan.stack (s : RzScan) : List Call :=
  if let some run := s.pending then run.call :: s.reversed else s.reversed

def RzScan.keep (s : RzScan) (call : Call) : RzScan :=
  if let some next := RzOperand.detect call then
    { s with reversed := s.stack, length := s.length + 1, pending := some (.start next.val) }
  else
    { s with reversed := call :: s.stack, length := s.length + 1, pending := none }

@[simp] theorem RzScan.keep_stack (s : RzScan) (call : Call) :
    (s.keep call).stack = call :: s.stack := by
  unfold keep
  split
  · rename_i next _
    simp [stack, next.property]
  · rfl

def RzScan.push (s : RzScan) (call : Call) : RzScan :=
  match s.pending, RzOperand.detect call with
  | some run, some next =>
    if run.wire = next.val.wire then
      let first := if run.merged then none else some run.terms.reverse
      { s with pending := some (run.push next.val.angle)
               trace := ⟨s.length - 1, run.wire, first, next.val.angle⟩ :: s.trace }
    else s.keep call
  | _, _ => s.keep call

def scanRz (code : List Call) : RzScan := code.foldl RzScan.push {}

def rewriteRz (p : Program) : Program × List RzStep :=
  let scan := scanRz p.code
  ({ p with code := scan.stack.reverse }, scan.trace.reverse)

/-- Replay current-circuit positions and original exact operands. Version 1
    traces also carry the entire accumulated left operand at each merge. -/
def replayRz (p : Program) (trace : List RzStep) (legacy := false) : Except String Program := do
  let mut reversed := []
  let mut position := 0
  let mut remaining := p.code
  let mut pending : Option RzRun := none
  for step in trace do
    if step.position < position then throw "rewrite trace is out of order"
    if step.position > position then
      if let some run := pending then
        reversed := run.call :: reversed
        position := position + 1
        pending := none
      for _ in [:step.position - position] do
        let call :: rest := remaining | throw "rewrite position is out of range"
        reversed := call :: reversed
        remaining := rest
      position := step.position
    let run ← match pending with
      | some run => pure run
      | none => do
        let call :: rest := remaining | throw "rewrite window is out of range"
        let some operand := RzOperand.detect call | throw "rewrite window does not match merge-rz"
        remaining := rest
        pure (RzRun.start operand.val)
    let call :: rest := remaining | throw "rewrite window is out of range"
    let some operand := RzOperand.detect call | throw "rewrite window does not match merge-rz"
    let first := if run.merged && !legacy then none else some run.terms.reverse
    unless run.wire == step.wire && operand.val.wire == step.wire &&
        decide (first = step.first ∧ operand.val.angle = step.second) do
      throw "rewrite bindings differ from the recorded angles or wire"
    remaining := rest
    pending := some (run.push operand.val.angle)
  if let some run := pending then reversed := run.call :: reversed
  return { p with code := reversed.reverse ++ remaining }

end LLVQM.IR.Rule
