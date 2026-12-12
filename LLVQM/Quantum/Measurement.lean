module

public import LLVQM.Quantum.Basic

/-! Computational-basis measurements, optionally followed by a unitary
conditioned on their result. The latter construction also models reset. -/
@[expose] public section
noncomputable section
namespace LLVQM.Quantum
open Matrix
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The projector onto basis states whose classical label satisfies `f x = b`. -/
def projector (f : α → Bool) (b : Bool) : Op α :=
  diagonal fun i => if f i = b then 1 else 0

omit [Fintype α] in
@[simp] theorem projector_adjoint (f : α → Bool) (b : Bool) :
    (projector f b)ᴴ = projector f b := by
  rw [projector, diagonal_conjTranspose]
  congr 1
  funext i
  simp [Pi.star_apply]

@[simp] theorem projector_sq (f : α → Bool) (b : Bool) :
    projector f b * projector f b = projector f b := by
  rw [projector, diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

omit [Fintype α] in
theorem projectors_complete (f : α → Bool) : ∑ b, projector f b = 1 := by
  rw [Fintype.sum_bool, projector, projector, diagonal_add, diagonal_eq_one]
  funext i
  cases f i <;> simp

theorem adjoint_mul (U : Unitary α) : U.valᴴ * U.val = 1 :=
  Matrix.UnitaryGroup.star_mul_self U

def corrected (f : α → Bool) (U : Bool → Unitary α) : Channel α Bool where
  kraus b := (U b).val * projector f b
  complete := by
    have h (b : Bool) : ((U b).val * projector f b)ᴴ * ((U b).val * projector f b) =
        projector f b := by
      rw [conjTranspose_mul, ← mul_assoc, mul_assoc _ (U b).valᴴ, adjoint_mul, mul_one,
        projector_adjoint, projector_sq]
    simp_rw [h]
    exact projectors_complete f

def measure (f : α → Bool) : Channel α Bool := corrected f (fun _ => 1)

@[simp] theorem measure_kraus (f : α → Bool) (b : Bool) :
    (measure f).kraus b = projector f b := by
  change (1 : Op α) * _ = _
  rw [one_mul]

theorem measure_probability (f : α → Bool) (ρ : Density α) (b : Bool) :
    (measure f).probability ρ b = ∑ x, if f x = b then ρ.born x else 0 := by
  simp only [Channel.probability, Channel.outcome, Positive.weight, measure_kraus,
    projector_adjoint]
  rw [trace_mul_cycle, projector_sq, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = b <;> simp [projector, diagonal_mul, Density.born, h]

/-- The single-wire Born rule for a pure state with arbitrary other wires. -/
theorem measure_pure (f : α → Bool) (ψ : Pure α) (b : Bool) :
    (measure f).probability ψ.density b = ∑ x, if f x = b then ‖ψ.ket x‖ ^ 2 else 0 := by
  simp_rw [measure_probability, Pure.born_eq_norm_sq]

theorem measure_repeat (f : α → Bool) (ρ : Density α) (b : Bool)
    (h : 0 < (measure f).probability ρ b) :
    (measure f).probability ((measure f).postselect ρ b h) b = 1 := by
  let σ := (measure f).postselect ρ b h
  have fix : projector f b * σ.matrix = σ.matrix := by
    simp only [σ, Channel.postselect, Positive.normalize, Channel.outcome, measure_kraus,
      Matrix.mul_smul, ← mul_assoc, projector_sq]
  change (measure f).probability σ b = 1
  simp only [Channel.probability, Channel.outcome, Positive.weight, measure_kraus,
    projector_adjoint]
  rw [trace_mul_cycle, projector_sq, fix, σ.trace_one, Complex.one_re]

end LLVQM.Quantum
