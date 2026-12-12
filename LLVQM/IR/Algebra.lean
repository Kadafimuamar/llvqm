import LLVQM.IR.Checker
import LLVQM.IR.Phase
import LLVQM.IR.Category
import LLVQM.IR.MathImports

noncomputable section
namespace LLVQM.IR
variable {R : Type} [CommRing R] [StarRing R]

abbrev Symbols (R : Type) := String → (k : ℕ) → (Fin k → R) → R

/-- Finite, first-order indices for the nullary phase operations. -/
def phaseIndex (q : ℚ) (xs : List (String × ℚ)) : Affine :=
  (q, (xs.map fun x => Finsupp.single x.1 x.2).sum)

def Term.spin {n} (a : Affine) : Term n :=
  .app (.phase a.1 (a.2.support.toList.map fun i => (i, a.2 i))) Fin.elim0

def Term.half {n} : Term n := .app .half Fin.elim0

def coefficientInterp (ops : Symbols R) (u : Affine → R) (b : R) : Interpretation R
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .add, xs => xs 0 + xs 1
  | _, .mul, xs => xs 0 * xs 1
  | _, .neg, xs => -xs 0
  | _, .adj, xs => star (xs 0)
  | _, .half, _ => b
  | _, .phase q xs, _ => u (phaseIndex q xs)
  | _, .named s k, xs => ops s k xs

theorem eval_spin {n} (ops : Symbols R) (u : Affine → R) (b : R) (a : Affine) (ρ : Fin n → R) :
    (Term.spin a).eval (coefficientInterp ops u b) ρ = u a := by
  change u (phaseIndex a.1 (a.2.support.toList.map fun i => (i, a.2 i))) = u a
  unfold phaseIndex
  rw [List.map_map, Finset.sum_map_toList]
  exact congrArg u (Prod.ext rfl (Finsupp.sum_single a.2))

/-- The phase-free H theory uses the trivial character. Program assignments
    always use coefficientInterp with their actual phase and half. -/
def ringInterp (ops : Symbols R) : Interpretation R :=
  coefficientInterp ops (fun _ => 1) 0

def closed (ops : Symbols R) (t : Term 0) := t.eval (ringInterp ops) Fin.elim0

structure HadamardLaw (h : R) : Prop where
  fixed : star h = h
  norm : 2 * h * h = 1

theorem of_inverse {s h : R} (hs : star s = s) (sq : s*s = 2) (inv : s*h = 1) :
    HadamardLaw h := by
  have he : 2*h = s := by rw [← sq, mul_assoc, inv, mul_one]
  have hi : star h * s = 1 := by rw [← hs, ← star_mul, inv, star_one]
  constructor
  · calc
      star h = star h * (s * h) := by rw [inv, mul_one]
      _ = h := by rw [← mul_assoc, hi, one_mul]
  · rw [he, inv]

/-- A presentation may use the full equational theory of the chosen class of
    coefficient rings. Each law must hold at every valuation in every member. -/
def ringTheory (allows : ∀ (S : Type) [CommRing S] [StarRing S], Symbols S → Prop) : Theory where
  law {n} x y := ∀ (S : Type) [CommRing S] [StarRing S] (ops : Symbols S), allows S ops →
    ∀ ρ : Fin n → S, x.eval (ringInterp ops) ρ = y.eval (ringInterp ops) ρ

def ringModel {allows : ∀ (S : Type) [CommRing S] [StarRing S], Symbols S → Prop}
    (ops : Symbols R) (h : allows R ops) : Model (ringTheory allows) R where
  interp := ringInterp ops
  satisfies law := law R ops h

def hValue (ops : Symbols R) : R := ops "h" 0 Fin.elim0
def hTheory : Theory := ringTheory fun _ _ _ ops => HadamardLaw (hValue ops)

def hModel (ops : Symbols R) (law : HadamardLaw (hValue ops)) : Model hTheory R :=
  ringModel (allows := fun _ _ _ o => HadamardLaw (hValue o)) ops law

def had (h x y : R) : Bool → R := fun b => if b then h * (x - y) else h * (x + y)

theorem had_sq {h : R} (H : HadamardLaw h) (x y : R) :
    had h (had h x y false) (had h x y true) = fun b => if b then y else x := by
  funext b
  cases b <;> simp [had]
  · linear_combination x * H.norm
  · linear_combination y * H.norm

/-- The H arrow acts on two amplitudes, not on two wires. -/
theorem eval_const {n} (ops : Symbols R) (ρ : Fin n → R) (s : String) :
    (Term.const s).eval (ringInterp ops) ρ = ops s 0 Fin.elim0 := by
  apply congrArg (ops s 0)
  funext i
  exact Fin.elim0 i

def hTerms (i : Fin 2) : Term 2 :=
  .const "h" * (.var 0 + (if i = 0 then .var 1 else -(.var 1)))

theorem eval_hTerms (ops : Symbols R) (ρ : Fin 2 → R) (i : Fin 2) :
    (hTerms i).eval (ringInterp ops) ρ =
      hValue ops * (ρ 0 + if i = 0 then ρ 1 else -ρ 1) := by
  change (Term.const "h").eval (ringInterp ops) ρ *
    (ρ 0 + (if i = 0 then Term.var 1 else -Term.var 1).eval (ringInterp ops) ρ) = _
  rw [eval_const]
  split <;> rfl

open CategoryTheory
abbrev two : Context hTheory := ⟨2⟩
def HArrow : two ⟶ two := fun i => cls hTheory (hTerms i)

theorem HArrow_sq : HArrow ≫ HArrow = 𝟙 two := by
  funext i
  change plug HArrow (cls hTheory (hTerms i)) = cls hTheory (.var i)
  have hc : plug HArrow (cls hTheory (hTerms i)) =
      cls hTheory ((hTerms i).subst hTerms) :=
    Quotient.sound (subst_congr _ fun j => Quotient.exact (Quotient.out_eq (HArrow j)))
  rw [hc]
  apply Quotient.sound
  apply Derives.given
  intro S _ _ ops law ρ
  rw [Term.eval_subst]
  simp only [eval_hTerms]
  have hs : 2 * hValue ops * hValue ops = 1 := law.norm
  have cases2 : (i : Fin 2) = (0 : Fin 2) ∨ (i : Fin 2) = (1 : Fin 2) :=
    (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases cases2 with rfl | rfl
  · change hValue ops * (hValue ops * (ρ 0 + ρ 1) + hValue ops * (ρ 0 + -ρ 1)) = ρ 0
    linear_combination ρ 0 * hs
  · change hValue ops * (hValue ops * (ρ 0 + ρ 1) + -(hValue ops * (ρ 0 + -ρ 1))) = ρ 1
    linear_combination ρ 1 * hs

theorem HArrow_eval (ops : Symbols R) (h : HadamardLaw (hValue ops)) (ρ : Fin 2 → R) :
    (evalFunctor (hModel ops h)).map HArrow ρ =
      fun i => had (hValue ops) (ρ 0) (ρ 1) (i != 0) := by
  funext i
  change (hTerms i).eval (ringInterp ops) ρ = _
  rw [eval_hTerms]
  have cases2 : (i : Fin 2) = (0 : Fin 2) ∨ (i : Fin 2) = (1 : Fin 2) :=
    (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases cases2 with rfl | rfl
  · rfl
  · change hValue ops * (ρ 0 + -ρ 1) = hValue ops * (ρ 0 - ρ 1)
    rw [sub_eq_add_neg]

/-- Finite sums of hermitian squares, including the empty sum. -/
inductive Weight : R → Prop
  | zero : Weight 0
  | sq (a : R) : Weight (star a * a)
  | add {x y : R} : Weight x → Weight y → Weight (x + y)

theorem Weight.mul {x y : R} (hx : Weight x) (hy : Weight y) : Weight (x*y) := by
  induction hx with
  | zero => simpa using (Weight.zero (R := R))
  | sq a =>
    induction hy with
    | zero => simpa using (Weight.zero (R := R))
    | sq b => convert Weight.sq (a*b) using 1; rw [star_mul]; ring
    | add _ _ h k => rw [mul_add]; exact .add h k
  | add _ _ h k => rw [add_mul]; exact .add h k

def W (R : Type) [CommRing R] [StarRing R] : Subsemiring R where
  carrier := {x | Weight x}
  zero_mem' := .zero
  one_mem' := by simpa using Weight.sq (1 : R)
  add_mem' := Weight.add
  mul_mem' := Weight.mul

def weight (a : R) : W R := ⟨_, Weight.sq a⟩

structure Probability (R : Type) [CommRing R] [StarRing R] where
  p : W R →+ NNReal
  one : p 1 = 1

structure Independent (P : Probability R) : Prop where
  mul : ∀ x y, P.p (x*y) = P.p x * P.p y

theorem Probability.normalized (p : Probability R) {ι : Type} (s : Finset ι)
    (w : ι → W R) (h : ∑ i ∈ s, w i = 1) : ∑ i ∈ s, p.p (w i) = 1 := by
  rw [← map_sum, h, p.one]

theorem tensor_independent {P : Probability R} (I : Independent P) (x y : R) :
    P.p (weight (x*y)) = P.p (weight x) * P.p (weight y) := by
  rw [← I.mul]
  congr 1
  apply Subtype.ext
  change star (x*y) * (x*y) = star x * x * (star y * y)
  rw [star_mul]; ring

theorem complex_nonneg {x : ℂ} (h : Weight x) : 0 ≤ x.re ∧ x.im = 0 := by
  induction h with
  | zero => simp
  | sq a =>
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    constructor
    · nlinarith [sq_nonneg a.re, sq_nonneg a.im]
    · ring
  | add _ _ h k => exact ⟨add_nonneg h.1 k.1, by simp [h.2,k.2]⟩

def complexProbability : Probability ℂ where
  p := { toFun := fun x => ⟨x.val.re, (complex_nonneg x.property).1⟩
         map_zero' := rfl
         map_add' := fun _ _ => rfl }
  one := rfl

theorem complex_independent : Independent complexProbability := by
  constructor
  intro x y
  apply Subtype.ext
  change (x.val * y.val).re = x.val.re * y.val.re
  rw [Complex.mul_re, (complex_nonneg x.property).2, zero_mul, sub_zero]

end LLVQM.IR
