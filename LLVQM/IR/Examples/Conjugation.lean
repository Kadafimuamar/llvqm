import LLVQM.IR.Lawvere
import LLVQM.IR.Symbolic

/-! Regression: complex conjugation preserves every cyclotomic identity
    but changes S. The two evaluation functors must distinguish the models. -/
noncomputable section
open LLVQM LLVQM.IR Complex
namespace LLVQM.IR.Conjugation

-- The circuit has a single S gate. Both assignments satisfy all features.
def p : IR.Program := {qubits := ["q"], code := [⟨.s,[],[0]⟩]}
theorem parsed : IR.read "llq 1\nqubit q\ngate s q" = .ok p := by cbv
def std := standard (fun _ => 0)
def altPhase : Phase ℂ where
  u x := star (std.phase.u x)
  zero := by rw [std.phase.zero, star_one]
  add a b := by rw [std.phase.add, star_mul, mul_comm]
  neg a := by rw [std.phase.neg]

def alt : Scalars ℂ := {std with phase := altPhase}

theorem altOK (f : Feature) : alt.supports f := by
  cases f with
  | phase => trivial
  | hadamard => exact standard_supports (fun _ => 0) .hadamard
  | half => exact standard_supports (fun _ => 0) .half
  | cyclotomic =>
     intro conjugated
     have e := (standard_cyclotomic (fun _ => 0) conjugated).map (starRingEnd ℂ)
     rw [Polynomial.map_cyclotomic] at e
     exact e

def ordinary := baseAssignment p rfl rfl std (standard_supports _)
def conjugated := baseAssignment p rfl rfl alt altOK

theorem entryDiffers : Exact.turn ordinary.data (piAngle (1/2)) true true ≠
    Exact.turn conjugated.data (piAngle (1/2)) true true := by
  simp only [Exact.turn, Exact.phases, Matrix.diagonal_apply_eq, ite_true]
  have e : piAngle (1/2) + piAngle (1/2) = piAngle 1 := by simp [piAngle]; norm_num
  rw [e]
  change Exact.spin std (piAngle 1) ≠ star (Exact.spin std (piAngle 1))
  unfold std
  rw [Exact.spin_i, Complex.star_def, Complex.conj_I]
  intro h
  have := congrArg Complex.im h
  norm_num at this

theorem differentGate : Exact.gate ordinary.data 1 .s [] [0] ≠ Exact.gate conjugated.data 1 .s [] [0] := by
  intro eq
  have h := congrArg (fun M => M (fun _ => true) (fun _ => true)) eq
  apply entryDiffers
  have he (u : Scalars ℂ) : Exact.wire 1 [] 0 (Exact.turn u (piAngle (1/2))) (fun _ => true) (fun _ => true) =
      Exact.turn u (piAngle (1/2)) true true := by
    simp only [Exact.wire, show 0 < (1:ℕ) by decide, dite_true, Matrix.submatrix_apply]
    rw [Matrix.blockDiagonal_apply, ite_eq_left rfl]
    rfl
  rw [← he, ← he]
  exact h


theorem differentFunctors :
    evalFunctor ordinary.coefficientModel ≠ evalFunctor conjugated.coefficientModel :=
  fun h => differentGate (Closed.gate_eq_of_functor_eq h 1 .s [] [0])

theorem differentModels : ordinary.coefficientModel ≠ conjugated.coefficientModel :=
  fun h => differentFunctors (congrArg evalFunctor h)

end LLVQM.IR.Conjugation
