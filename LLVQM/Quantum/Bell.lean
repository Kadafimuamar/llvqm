module

public import LLVQM.Quantum.Gates

/-! An exact two-wire calculation using the same addressed gates, channels
and projectors as the program semantics. -/
@[expose] public section
noncomputable section
namespace LLVQM.Quantum
open Matrix Gates

variable {α : Type} [Fintype α] [DecidableEq α]

theorem unitary_evolve (U : Unitary α) (ρ : Positive α) :
    ((Channel.ofUnitary U).evolve ρ).matrix = U.val * ρ.matrix * U.valᴴ := by
  simp [Channel.evolve, Channel.outcome, Channel.ofUnitary]

/-- Evolving a basis preparation selects the corresponding column. -/
theorem basis_evolve (U : Op α) (x i j : α) :
    (U * (Pure.basis x).density.matrix * Uᴴ) i j = U i x * star (U j x) := by
  have hs : star (Pi.single x 1 : α → ℂ) = Pi.single x 1 := by
    funext y
    by_cases h : y = x <;> simp [h]
  change (U * vecMulVec (Pi.single x 1) (star (Pi.single x 1 : α → ℂ)) * Uᴴ) i j = _
  rw [hs, mul_vecMulVec, vecMulVec_mul, mulVec_single_one, single_one_vecMul]
  rfl

theorem measure_diag (f : α → Bool) (ρ : Positive α) (b : Bool) (i : α) :
    ((measure f).outcome ρ b).matrix i i = if f i = b then ρ.matrix i i else 0 := by
  simp only [Channel.outcome, measure_kraus, projector_adjoint]
  by_cases h : f i = b <;> simp [projector, h]

namespace Bell

def pair (a b : Bool) : Basis 2 := fun i => if i = 0 then a else b

private def pairEquiv : Bool × Bool ≃ Basis 2 where
  toFun p := pair p.1 p.2
  invFun i := (i 0, i 1)
  left_inv p := by simp [pair]
  right_inv i := by
    funext j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp [pair]

theorem sum_two (f : Basis 2 → ℂ) :
    ∑ i, f i = f (pair true true) + f (pair true false) +
      (f (pair false true) + f (pair false false)) := by
  rw [← pairEquiv.sum_comp f, Fintype.sum_prod_type]
  simp [pairEquiv]

def H : Unitary (Basis 2) := onWire 2 [] 0 hadamard
def CX : Unitary (Basis 2) := onWire 2 [0] 1 x

theorem rest_eq (a b : Fin 2) (h : a ≠ b) (i j : Basis 2) :
    (fun k : { k // k ≠ a } => i k.val) = (fun k => j k.val) ↔ i b = j b := by
  constructor
  · intro e
    exact congrFun e ⟨b, h.symm⟩
  · intro e
    funext k
    have : k.val = b := by have := k.property; omega
    rw [this, e]

theorem H_entry (i j : Basis 2) :
    H.val i j = if i 1 = j 1 then hadamard.val (i 0) (j 0) else 0 := by
  simp [H, onWire, multiplex, Matrix.blockDiagonal_apply, Equiv.funSplitAt,
    rest_eq 0 1 (by decide)]

private theorem CX_entry (i j : Basis 2) :
    CX.val i j = if i 0 = j 0 then
      (if i 0 then x.val else (1 : Op Bool)) (i 1) (j 1) else 0 := by
  cases h : i 0 <;>
    simp [CX, onWire, multiplex, Matrix.blockDiagonal_apply, Equiv.funSplitAt,
      rest_eq 1 0 (by decide), h]

theorem column (i : Basis 2) :
    (CX.val * H.val) i (fun _ => false) =
      if i 0 = i 1 then (Real.sqrt (1/2) : ℂ) else 0 := by
  rw [Matrix.mul_apply, sum_two]
  cases h : i 0 <;> cases k : i 1 <;>
    simp [CX_entry, H_entry, pair, h, k, Gates.hadamard, x, realGate]
  simp [Matrix.one_apply, k, pair]

def prepared : Positive (Basis 2) :=
  (Channel.ofUnitary CX).evolve ((Channel.ofUnitary H).evolve
    (Pure.basis (fun _ => false)).density.toPositive)

theorem diagonal (i : Basis 2) :
    prepared.matrix i i = if i 0 = i 1 then (1/2 : ℂ) else 0 := by
  have hs : Real.sqrt (1/2) * Real.sqrt (1/2) = 1/2 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  unfold prepared
  rw [unitary_evolve, unitary_evolve, ← mul_assoc, ← mul_assoc, mul_assoc _ H.valᴴ,
    ← conjTranspose_mul, basis_evolve, column]
  split
  · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hs]
    norm_num
  · simp

theorem joint (a b : Bool) :
    ((measure (bitAt 1)).outcome ((measure (bitAt 0)).outcome prepared a) b).weight =
      if a = b then 1/2 else 0 := by
  rw [Positive.weight, Matrix.trace, sum_two]
  cases a <;> cases b <;>
    norm_num [Matrix.diag, measure_diag, diagonal, bitAt, pair]

end Bell
end LLVQM.Quantum
