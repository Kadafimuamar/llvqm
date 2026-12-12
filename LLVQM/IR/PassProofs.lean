import LLVQM.IR.Passes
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

private theorem cancelXStep_sound (d : Scalars R) (n : Nat) (call : Call) (suffix : List Call) :
    circuit d n (cancelXStep call suffix) = circuit d n (call :: suffix) := by
  unfold cancelXStep
  split
  next q r rest =>
    split
    · rename_i eq
      subst r
      change circuit d n rest =
        (circuit d n rest * Exact.wire n [] q Exact.x) * Exact.wire n [] q Exact.x
      rw [mul_assoc, wire_x_mul_x, mul_one]
    · rfl
  next => rfl

theorem cancelX_sound (d : Scalars R) (n : Nat) (code : List Call) :
    circuit d n (cancelAdjacentX code) = circuit d n code := by
  induction code with
  | nil => rfl
  | cons call suffix ih =>
    change circuit d n (cancelXStep call (cancelAdjacentX suffix)) = circuit d n (call :: suffix)
    rw [cancelXStep_sound]
    simp only [circuit, ih]

/-- The pass changes only the gate list. -/
theorem Pass.interface (pass : Pass) (p : Program) :
    { (pass.run p) with code := p.code } = p := by
  cases pass
  cases p
  rfl

private theorem cancelXStep_needs (call : Call) (suffix : List Call) :
    (cancelXStep call suffix).flatMap Call.needs = (call :: suffix).flatMap Call.needs := by
  unfold cancelXStep
  split
  next => split <;> rfl
  next => rfl

private theorem cancelAdjacentX_needs (code : List Call) :
    (cancelAdjacentX code).flatMap Call.needs = code.flatMap Call.needs := by
  induction code with
  | nil => rfl
  | cons call suffix ih =>
    change (cancelXStep call (cancelAdjacentX suffix)).flatMap Call.needs = _
    rw [cancelXStep_needs]
    simp only [List.flatMap_cons, ih]

theorem Pass.preservesAssumptions (pass : Pass) (p : Program) :
    (pass.run p).assumptions = p.assumptions := by
  cases pass
  simp only [Pass.run, Program.assumptions, Program.needs, cancelAdjacentX_needs]

/-- For any one interpretation of the input, the full operator is preserved. -/
theorem Pass.preservesCircuit (pass : Pass) (p : Program) (d : Scalars R) :
    circuit d p.qubits.length (pass.run p).code = circuit d p.qubits.length p.code := by
  cases pass
  exact cancelX_sound d p.qubits.length p.code

theorem Pass.preservesReadout (pass : Pass) (p : Program) (d : Scalars R) (out : List Bool) :
    readoutWeight d (pass.run p) out = readoutWeight d p out := by
  cases pass
  change (∑ i : Basis p.qubits.length, if observe p i = out then
    weight (circuit d p.qubits.length (cancelAdjacentX p.code) i (fun _ => false)) else 0) = _
  rw [cancelX_sound]
  rfl

end LLVQM.IR
