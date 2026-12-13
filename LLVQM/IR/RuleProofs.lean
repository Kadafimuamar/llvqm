import LLVQM.IR.RuleRewrite
import LLVQM.IR.PassProofs

noncomputable section
namespace LLVQM.IR.Rule

/-- Equality of the full operator for every placement, exact substitution and
    coefficient model meeting the rule conditions. -/
def Sound (r : Rule) : Prop :=
  ∀ (R : Type) [CommRing R] [StarRing R] (d : Scalars R)
    (width : Nat) (wire : Nat → Nat) (angle : String → Angle),
    let lhs := r.instantiate wire angle r.lhs
    let rhs := r.instantiate wire angle r.rhs
    r.WiresFit width wire →
    (∀ f ∈ r.requires ++ (lhs ++ rhs).flatMap Call.needs, d.supports f) →
    (∀ e ∈ r.angleEqualities,
      normalize (r.substituteAngle angle e.lhs) = normalize (r.substituteAngle angle e.rhs)) →
    circuit d width lhs = circuit d width rhs

structure Certified where
  candidate : Checked
  preservesOperator : candidate.rule.Sound

def cancelX : Rule where
  name := "cancel-x"
  wires := ["q"]
  lhs := [⟨.x, [], [0]⟩, ⟨.x, [], [0]⟩]
  rhs := []

theorem cancelX_sound : cancelX.Sound := by
  intro R _ _ d width wire angle
  dsimp only
  intro _ _ _
  let call : Call := ⟨.x, [], [wire 0]⟩
  change circuit d width [call, call] = circuit d width []
  have reduced : cancelAdjacentX [call, call] = [] := by
    simp [cancelAdjacentX, Pass.cancelAdjacent, Pass.cancelStep, Pass.matches, Pass.cancelGate, Gate.arity, call]
  have h := LLVQM.IR.cancelX_sound d width [call, call]
  rw [reduced] at h
  exact h.symm

def certifiedCancelX : Certified :=
  ⟨⟨cancelX, by decide⟩, cancelX_sound⟩

open Matrix LLVQM.Quantum

variable {R : Type} [CommRing R] [StarRing R]

private theorem rz_mul (d : Scalars R) (a b : Affine) :
    Exact.rz d b * Exact.rz d a = Exact.rz d (a + b) := by
  unfold Exact.rz Exact.phases Exact.spin
  rw [diagonal_mul_diagonal]
  congr 1
  funext bit
  rw [← d.phase.add]
  congr 1
  cases bit <;> simp [add_comm]

private theorem wire_rz_mul (d : Scalars R) (width wire : Nat) (a b : Affine) :
    Exact.wire width [] wire (Exact.rz d b) * Exact.wire width [] wire (Exact.rz d a) =
      Exact.wire width [] wire (Exact.rz d (a + b)) := by
  unfold Exact.wire
  split
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    simp only [List.all_nil, ite_true, rz_mul]
  · simp

theorem RzPair.preservesOperator (d : Scalars R) (width : Nat) (p : RzPair) :
    circuit d width p.calls = circuit d width [p.replacement] := by
  simp only [RzPair.calls, RzPair.replacement, circuit, one_mul]
  change Exact.wire width [] p.wire (Exact.rz d (normalize p.second)) *
      Exact.wire width [] p.wire (Exact.rz d (normalize p.first)) =
    Exact.wire width [] p.wire (Exact.rz d (normalize (p.first ++ p.second)))
  rw [wire_rz_mul]
  simp [normalize, List.map_append, List.sum_append]

private theorem scale_angle_one (a : Angle) :
    a.map (fun term => { term with factor := 1 * term.factor }) = a := by
  induction a with
  | nil => rfl
  | cons piece rest ih => rw [List.map_cons, ih, one_mul]

theorem mergeRz_sound : mergeRz.Sound := by
  intro R _ _ d width wire angle
  dsimp only
  intro _ _ _
  simpa [mergeRz, instantiate, substituteAngle, scale_angle_one, RzPair.calls, RzPair.replacement]
    using (RzPair.preservesOperator d width ⟨wire 0, angle "a", angle "b"⟩)

def certifiedMergeRz : Certified := ⟨⟨mergeRz, by decide⟩, mergeRz_sound⟩

private theorem circuit_append (d : Scalars R) (width : Nat) (xs ys : List Call) :
    circuit d width (xs ++ ys) = circuit d width ys * circuit d width xs := by
  induction xs with
  | nil => simp [circuit]
  | cons x xs ih => simp [circuit, ih, mul_assoc]

private theorem RzScan.push_preserves (d : Scalars R) (width : Nat) (s : RzScan) (next : Call) :
    circuit d width (s.push next).stack.reverse =
      Exact.denote d width next * circuit d width s.stack.reverse := by
  unfold RzScan.push
  cases hs : s.pending with
  | none => simp [List.reverse_cons, circuit_append, circuit]
  | some run =>
    cases hn : RzOperand.detect next with
    | none => simp [List.reverse_cons, circuit_append, circuit]
    | some operand =>
      by_cases he : run.wire = operand.val.wire
      · simp only [hs, ite_eq_left he, RzScan.stack, List.reverse_cons]
        rw [RzRun.push_call, circuit_append, circuit_append]
        let pair : RzPair := ⟨run.wire, run.terms.reverse, operand.val.angle⟩
        have call : (⟨.rz, [operand.val.angle], [run.wire]⟩ : Call) = next := by
          rw [he]
          exact operand.property
        have localEq := pair.preservesOperator d width
        simp only [RzPair.calls, pair, circuit, one_mul, call] at localEq
        simp only [circuit, one_mul, RzRun.call]
        rw [← localEq, mul_assoc]
      · simp [he, List.reverse_cons, circuit_append, circuit]

private theorem foldl_preserves (d : Scalars R) (width : Nat) (code : List Call) (s : RzScan) :
    circuit d width (code.foldl RzScan.push s).stack.reverse =
      circuit d width (s.stack.reverse ++ code) := by
  induction code generalizing s with
  | nil => simp
  | cons next rest ih =>
    rw [List.foldl_cons, ih, circuit_append, RzScan.push_preserves, circuit_append]
    simp only [circuit, mul_assoc]

theorem rewriteRz_preservesCircuit (d : Scalars R) (p : Program) :
    circuit d p.qubits.length (rewriteRz p).1.code = circuit d p.qubits.length p.code := by
  simpa [rewriteRz, scanRz, RzScan.stack] using foldl_preserves d p.qubits.length p.code {}

theorem rewriteRz_preservesReadout (d : Scalars R) (p : Program) (out : List Bool) :
    readoutWeight d (rewriteRz p).1 out = readoutWeight d p out := by
  have shape : (rewriteRz p).1 = { p with code := (rewriteRz p).1.code } := rfl
  rw [shape]
  change (∑ i : Basis p.qubits.length, if observe p i = out then
    weight (circuit d p.qubits.length (rewriteRz p).1.code i (fun _ => false)) else 0) = _
  rw [rewriteRz_preservesCircuit]
  rfl

end LLVQM.IR.Rule
