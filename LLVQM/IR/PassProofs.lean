import LLVQM.IR.PassCore
import LLVQM.IR.Semantics

noncomputable section
namespace LLVQM.IR

open Matrix LLVQM.Quantum

variable {R : Type} [CommRing R] [StarRing R]

omit [StarRing R] in
private theorem x_mul_x : (Exact.x : Exact.Mat R) * Exact.x = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Exact.x, Exact.twoByTwo, Matrix.mul_apply]

omit [StarRing R] in
private theorem wire_x_mul_x (n q : Nat) :
    Exact.wire n [] q (Exact.x : Exact.Mat R) * Exact.wire n [] q Exact.x = 1 := by
  unfold Exact.wire
  split
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    simp [x_mul_x]
    exact Matrix.blockDiagonal_one
  · simp

private def matrixPassModel (d : Scalars R) (n : Nat) :
    PassModel (Matrix (Basis n) (Basis n) R) where
  applyGate c state := Exact.denote d n c * state
  x_twice q state := by
    change Exact.wire n [] q Exact.x * (Exact.wire n [] q Exact.x * state) = state
    rw [← mul_assoc, wire_x_mul_x, one_mul]

private theorem matrixPassModel_eval (d : Scalars R) (n : Nat) (code : List Call)
    (initial : Matrix (Basis n) (Basis n) R) :
    (matrixPassModel d n).eval code initial = circuit d n code * initial := by
  induction code generalizing initial with
  | nil => simp [PassModel.eval, circuit]
  | cons c cs ih =>
    change (matrixPassModel d n).eval cs (Exact.denote d n c * initial) =
      (circuit d n cs * Exact.denote d n c) * initial
    rw [ih, mul_assoc]

theorem cancelX_sound (d : Scalars R) (n : Nat) (code : List Call) :
    circuit d n (cancelAdjacentX code) = circuit d n code := by
  simpa only [matrixPassModel_eval, mul_one] using
    cancelAdjacentX_eval (matrixPassModel d n) code 1

/-- For any one interpretation of the input, the full operator is preserved. -/
theorem Pass.preservesCircuit (pass : Pass) (p : Program) (d : Scalars R) :
    circuit d p.qubits.length (pass.run p).code = circuit d p.qubits.length p.code := by
  simpa only [matrixPassModel_eval, mul_one] using
    pass.preservesEvaluation p (matrixPassModel d p.qubits.length) 1

theorem Pass.preservesReadout (pass : Pass) (p : Program) (d : Scalars R) (out : List Bool) :
    readoutWeight d (pass.run p) out = readoutWeight d p out := by
  cases pass
  change (∑ i : Basis p.qubits.length, if observe p i = out then
    weight (circuit d p.qubits.length (cancelAdjacentX p.code) i (fun _ => false)) else 0) = _
  rw [cancelX_sound]
  rfl

end LLVQM.IR
