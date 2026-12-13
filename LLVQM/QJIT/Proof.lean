import LLVQM.QJIT
import LLVQM.IR.Semantics
import Lean.Util.CollectAxioms

namespace LLVQM.QJIT

open LLVQM.IR Matrix

universe u v w
variable {sig : Signature.{u,v,w}} {R : Type} [CommRing R] [StarRing R]

private theorem circuit_append (d : Scalars R) (n : Nat) (a b : List Call) :
    circuit d n (a ++ b) = circuit d n b * circuit d n a := by
  induction a with
  | nil => simp [circuit]
  | cons c cs ih => simp only [List.cons_append, circuit, ih, mul_assoc]

/-- Compose the operators of the two concrete instances independently of
the linking implementation. Use the frame's ordered wire basis. -/
noncomputable def referenceOperator (d : Scalars R) (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) :=
  let n := (sig.frame T width args).layout.qubits.length
  circuit d n (right.code T width args) * circuit d n (left.code T width args)

theorem link_operator (d : Scalars R) (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) :
    circuit d ((left.link right).program T width args).qubits.length
        ((left.link right).program T width args).code =
      referenceOperator d left right T width args :=
  circuit_append d _ _ _

theorem checked_link_operator (d : Scalars R) (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width)
    (instance' : { m : Module // m.program = (left.link right).program T width args }) :
    HEq (circuit d instance'.val.program.qubits.length instance'.val.program.code)
      (referenceOperator d left right T width args) := by
  rw [instance'.property]
  exact heq_of_eq (link_operator d left right T width args)

theorem link_interface (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) :
    { (left.link right).program T width args with code := [] } =
      (sig.frame T width args).layout := by
  unfold Family.program Frame.program
  cases sig.frame T width args with
  | mk layout width_eq empty => cases layout; cases empty; rfl

/-- Explicit declarations stay fixed. The implicit presentation supplies
precisely the features needed by either component. -/
theorem link_assumptions (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) (feature : Feature) :
    feature ∈ ((left.link right).program T width args).assumptions ↔
      feature ∈ (left.program T width args).assumptions ∨
        feature ∈ (right.program T width args).assumptions := by
  simp only [Family.program, Frame.program, Family.link, Program.assumptions]
  by_cases h : (sig.frame T width args).layout.theory.isSome = true
  · simp [h]
  · simp [h, Program.needs, List.flatMap_append]

noncomputable def referenceReadout (d : Scalars R) (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) (out : List Bool) :
    W R :=
  let frame := (sig.frame T width args).layout
  ∑ i : LLVQM.Quantum.Basis frame.qubits.length,
    if observe frame i = out then
      weight (referenceOperator d left right T width args i (fun _ => false))
    else 0

theorem link_readout (d : Scalars R) (left right : Family sig)
    (T : Sort u) (width : Nat) (args : sig.Args T width) (out : List Bool) :
    readoutWeight d ((left.link right).program T width args) out =
      referenceReadout d left right T width args out := by
  unfold readoutWeight referenceReadout amplitude
  rw [link_operator]
  rfl

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``link_operator, ``checked_link_operator, ``link_interface,
      ``link_assumptions, ``link_readout, ``Artifact.qir_lower] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"

end LLVQM.QJIT
