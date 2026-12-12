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

structure RzStep where
  position : Nat
  pair : RzPair
  deriving Repr, DecidableEq

structure RzScan where
  reversed : List Call := []
  length : Nat := 0
  trace : List RzStep := []

def RzScan.keep (s : RzScan) (call : Call) : RzScan :=
  { s with reversed := call :: s.reversed, length := s.length + 1 }

def RzScan.push (s : RzScan) (call : Call) : RzScan :=
  match s.reversed with
  | previous :: rest =>
    match RzPair.detect previous call with
    | some found => { s with
        reversed := found.val.replacement :: rest
        trace := ⟨s.length - 1, found.val⟩ :: s.trace }
    | none => s.keep call
  | [] => s.keep call

def scanRz (code : List Call) : RzScan := code.foldl RzScan.push {}

def rewriteRz (p : Program) : Program × List RzStep :=
  let scan := scanRz p.code
  ({ p with code := scan.reversed.reverse }, scan.trace.reverse)

/-- Replay the recorded current-circuit positions and exact bindings in one
    traversal. Successive merges at the same position consume a growing run. -/
def replayRz (p : Program) (trace : List RzStep) : Except String Program := do
  let mut reversed := []
  let mut position := 0
  let mut remaining := p.code
  for step in trace do
    if step.position < position then throw "rewrite trace is out of order"
    for _ in [:step.position - position] do
      let call :: rest := remaining | throw "rewrite position is out of range"
      reversed := call :: reversed
      remaining := rest
    position := step.position
    let left :: right :: rest := remaining | throw "rewrite window is out of range"
    let some pair := RzPair.detect left right | throw "rewrite window does not match merge-rz"
    unless pair.val == step.pair do throw "rewrite bindings differ from the recorded angles or wire"
    remaining := pair.val.replacement :: rest
  return { p with code := reversed.reverse ++ remaining }

end LLVQM.IR.Rule
