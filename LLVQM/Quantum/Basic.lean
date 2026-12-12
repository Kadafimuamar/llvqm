module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite-dimensional quantum states and trace-preserving Kraus maps.
A branch carries its probability in its trace, including zero-probability
branches. Normalization is needed only when conditioning on an outcome. -/
@[expose] public section
noncomputable section
namespace LLVQM.Quantum
open Matrix
open scoped ComplexOrder Kronecker

abbrev Hilbert (α : Type) [Fintype α] := EuclideanSpace ℂ α
abbrev Op (α : Type) := Matrix α α ℂ
abbrev Unitary (α : Type) [Fintype α] [DecidableEq α] := Matrix.unitaryGroup α ℂ

structure Pure (α : Type) [Fintype α] where
  ket : Hilbert α
  normalized : ‖ket‖ = 1

structure Positive (α : Type) where
  matrix : Op α
  positive : matrix.PosSemidef

structure Density (α : Type) [Fintype α] extends Positive α where
  trace_one : matrix.trace = 1

variable {α β ι : Type} [Fintype α]

def Positive.weight (ρ : Positive α) : ℝ := ρ.matrix.trace.re

theorem Positive.weight_nonneg (ρ : Positive α) : 0 ≤ ρ.weight :=
  (Complex.nonneg_iff.mp ρ.positive.trace_nonneg).1

theorem Positive.trace_eq_weight (ρ : Positive α) : ρ.matrix.trace = (ρ.weight : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp ρ.positive.trace_nonneg).2.symm

@[simp] theorem Density.weight_one (ρ : Density α) : ρ.weight = 1 := by
  simp [Positive.weight, ρ.trace_one]

def Positive.normalize (ρ : Positive α) (h : 0 < ρ.weight) : Density α where
  matrix := (ρ.weight : ℂ)⁻¹ • ρ.matrix
  positive := ρ.positive.smul (inv_nonneg.mpr (Complex.nonneg_iff.mpr ⟨h.le, rfl⟩))
  trace_one := by
    rw [trace_smul, ρ.trace_eq_weight, smul_eq_mul]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')

/-- The rank-one density matrix |ψ⟩⟨ψ|. -/
def Pure.density (ψ : Pure α) : Density α where
  matrix := vecMulVec (⇑ψ.ket) (star (⇑ψ.ket))
  positive := posSemidef_vecMulVec_self_star _
  trace_one := by
    rw [trace_vecMulVec, dotProduct]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, ψ.normalized, one_pow, Complex.ofReal_one]

def Pure.basis [DecidableEq α] (x : α) : Pure α where
  ket := EuclideanSpace.single x 1
  normalized := by simp

/-- Born probability in the computational basis. -/
def Density.born (ρ : Density α) (x : α) : ℝ := (ρ.matrix x x).re

theorem Density.born_nonneg (ρ : Density α) (x : α) : 0 ≤ ρ.born x :=
  (Complex.nonneg_iff.mp ρ.positive.diag_nonneg).1

theorem Density.sum_born (ρ : Density α) : ∑ x, ρ.born x = 1 := by
  simpa [born, Matrix.trace, Complex.re_sum] using congrArg Complex.re ρ.trace_one

theorem Pure.born_eq_norm_sq (ψ : Pure α) (x : α) : ψ.density.born x = ‖ψ.ket x‖ ^ 2 := by
  change (ψ.ket x * (starRingEnd ℂ) (ψ.ket x)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A finite Kraus representation. Keeping the outcome index gives a
measurement instrument. Forgetting it gives the nonselective channel. -/
structure Channel (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] where
  kraus : ι → Op α
  complete : ∑ i, (kraus i)ᴴ * kraus i = 1

variable [DecidableEq α] [Fintype ι]

namespace Channel

def ofUnitary (U : Unitary α) : Channel α Unit where
  kraus _ := U.val
  complete := by rw [Fintype.sum_unique]; exact Matrix.UnitaryGroup.star_mul_self U

variable (E : Channel α ι)

/-- The underlying complex-linear map on the full matrix algebra. -/
def linear : Op α →ₗ[ℂ] Op α where
  toFun A := ∑ i, E.kraus i * A * (E.kraus i)ᴴ
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r A := by simp [Finset.smul_sum]

def outcome (ρ : Positive α) (i : ι) : Positive α :=
  ⟨E.kraus i * ρ.matrix * (E.kraus i)ᴴ, ρ.positive.mul_mul_conjTranspose_same _⟩

def evolve (ρ : Positive α) : Positive α where
  matrix := ∑ i, (E.outcome ρ i).matrix
  positive := posSemidef_sum _ fun i _ => (E.outcome ρ i).positive

theorem linear_trace (A : Op α) : (E.linear A).trace = A.trace := by
  change (∑ i, E.kraus i * A * (E.kraus i)ᴴ).trace = _
  rw [trace_sum]
  calc
    _ = ∑ i, ((E.kraus i)ᴴ * E.kraus i * A).trace :=
      Finset.sum_congr rfl fun i _ => trace_mul_cycle _ _ _
    _ = _ := by rw [← trace_sum, ← Finset.sum_mul, E.complete, one_mul]

theorem trace_preserving (ρ : Positive α) : (E.evolve ρ).matrix.trace = ρ.matrix.trace :=
  E.linear_trace ρ.matrix

@[simp] theorem weight_evolve (ρ : Positive α) : (E.evolve ρ).weight = ρ.weight :=
  congrArg Complex.re (E.trace_preserving ρ)

theorem outcome_sum (ρ : Positive α) : ∑ i, (E.outcome ρ i).weight = ρ.weight := by
  simpa only [Positive.weight, evolve, trace_sum, Complex.re_sum] using E.weight_evolve ρ

def apply (ρ : Density α) : Density α :=
  ⟨E.evolve ρ.toPositive, (E.trace_preserving _).trans ρ.trace_one⟩

def probability (ρ : Density α) (i : ι) : ℝ := (E.outcome ρ.toPositive i).weight

theorem probability_nonneg (ρ : Density α) (i : ι) : 0 ≤ E.probability ρ i :=
  (E.outcome _ i).weight_nonneg

theorem probability_sum (ρ : Density α) : ∑ i, E.probability ρ i = 1 :=
  (E.outcome_sum ρ.toPositive).trans ρ.weight_one

def postselect (ρ : Density α) (i : ι) (h : 0 < E.probability ρ i) : Density α :=
  (E.outcome ρ.toPositive i).normalize h

/-- The same local operation in the presence of an arbitrary finite ancilla. -/
def amplify (β : Type) [Fintype β] [DecidableEq β] : Channel (α × β) ι where
  kraus i := E.kraus i ⊗ₖ (1 : Op β)
  complete := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
    have h : ∀ f : ι → Op α, (∑ i, f i ⊗ₖ (1 : Op β)) = (∑ i, f i) ⊗ₖ (1 : Op β) := by
      intro f
      ext
      simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [h, E.complete, one_kronecker_one]

/-- On product inputs amplification acts as E ⊗ id. -/
theorem amplify_tensor [Fintype β] [DecidableEq β] (A : Op α) (B : Op β) :
    (E.amplify β).linear (A ⊗ₖ B) = E.linear A ⊗ₖ B := by
  change (∑ i, (E.kraus i ⊗ₖ (1 : Op β)) * (A ⊗ₖ B) * (E.kraus i ⊗ₖ (1 : Op β))ᴴ) =
    (∑ i, E.kraus i * A * (E.kraus i)ᴴ) ⊗ₖ B
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one]
  ext
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

theorem completely_positive [Fintype β] [DecidableEq β] {A : Op (α × β)} (h : A.PosSemidef) :
    ((E.amplify β).linear A).PosSemidef :=
  ((E.amplify β).evolve ⟨A, h⟩).positive

end Channel
end LLVQM.Quantum
