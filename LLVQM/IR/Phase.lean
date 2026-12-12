import LLVQM.IR.Syntax
import LLVQM.IR.Coefficients
import LLVQM.IR.MathImports

noncomputable section
namespace LLVQM.IR
open scoped Real
open Complex

/-- The empty string denotes a unit radian. Pi is deliberately kept separate. -/
abbrev Exponents := String →₀ ℚ
abbrev Affine := ℚ × Exponents
abbrev GroupRing := AddMonoidAlgebra Coeff.A Exponents

def piAngle (q : ℚ) : Affine := (q, 0)
def part (p : Piece) : Affine :=
  if p.symbol = "pi" then piAngle p.factor else (0, Finsupp.single p.symbol p.factor)

def normalize (a : Angle) : Affine := (a.map part).sum

def values (θ : String → ℝ) (x : String) : ℝ := if x = "" then 1 else θ x

def angleValue (θ : String → ℝ) : Affine →ₗ[ℚ] ℝ where
  toFun a := a.1 • Real.pi + Finsupp.linearCombination ℚ (values θ) a.2
  map_add' a b := by simp [add_smul]; abel
  map_smul' c a := by simp [smul_add, mul_smul]

@[simp] theorem piAngle_eval (θ : String → ℝ) (q : ℚ) :
    angleValue θ (piAngle q) = (q : ℝ) * π := by
  simp [piAngle, angleValue, Rat.smul_def]

theorem normalize_eval (θ : String → ℝ) (a : Angle) :
    angleValue θ (normalize a) =
    (a.map fun p => (p.factor : ℝ) * (if p.symbol = "pi" then π else values θ p.symbol)).sum := by
  induction a with
  | nil => simp [normalize]
  | cons p ps ih =>
    change angleValue θ (part p + normalize ps) = _
    rw [map_add, ih]
    by_cases hp : p.symbol = "pi" <;> simp [part, hp, angleValue, piAngle, Rat.smul_def]

/-- Meaning of the source summands, before normalization. The character
    and matrix definitions are not used in this relation. -/
inductive AngleMeaning (params : List String) (θ : String → ℝ) :
    List String → ℝ → Prop where
  | nil : AngleMeaning params θ [] 0
  | cons {s ss q x r} : ParsesPiece params s ⟨q,x⟩ → AngleMeaning params θ ss r →
      AngleMeaning params θ (s :: ss) ((q : ℝ) * (if x = "pi" then π else values θ x) + r)

theorem ParsesAngle.meaning {params s a} (h : ParsesAngle params s a) (θ : String → ℝ) :
    AngleMeaning params θ (s.splitOn "+") (angleValue θ (normalize a)) := by
  rw [normalize_eval]
  unfold ParsesAngle at h
  generalize s.splitOn "+" = parts at *
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

theorem angle_eval_sound {params s a} (h : angle? params s = some a) (θ : String → ℝ) :
    AngleMeaning params θ (s.splitOn "+") (angleValue θ (normalize a)) :=
  (angle_sound h).meaning θ

def halfExp (t : ℝ) : ℂ := exp (↑(t / 2) * I)

@[simp] theorem halfExp_zero : halfExp 0 = 1 := by simp [halfExp]
theorem halfExp_add (x y : ℝ) : halfExp (x+y) = halfExp x * halfExp y := by
  simp [halfExp, add_div, add_mul, exp_add]
theorem halfExp_neg (x : ℝ) : halfExp (-x) = star (halfExp x) := by
  unfold halfExp
  rw [Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, neg_div, ofReal_neg, neg_mul, mul_neg]

/-- A coefficient model with a character on the full rational vector space.
    It is only needed for the phase fragment. -/
structure Phase (R : Type) [CommRing R] [StarRing R] where
  u : Affine → R
  zero : u 0 = 1
  add : ∀ x y, u (x+y) = u x * u y
  neg : ∀ x, u (-x) = star (u x)

variable {R : Type} [CommRing R] [StarRing R]

theorem Phase.norm (P : Phase R) (x : Affine) : star (P.u x) * P.u x = 1 := by
  rw [← P.neg, ← P.add, neg_add_cancel, P.zero]

theorem Phase.nsmul (P : Phase R) (x : Affine) (n : ℕ) : P.u (n • x) = P.u x ^ n := by
  induction n with
  | zero => simp [P.zero]
  | succ n ih => rw [succ_nsmul, P.add, ih, pow_succ]

theorem Phase.split (P : Phase R) (x : Affine) {n : ℕ} (hn : 0 < n) :
    P.u ((n : ℚ)⁻¹ • x) ^ n = P.u x := by
  rw [← P.nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

def Phase.Cyclotomic (P : Phase R) : Prop :=
  ∀ n : Coeff.Index, (Polynomial.cyclotomic n.val R).IsRoot (P.u (piAngle (4 / n.val)))

def standardPhase (θ : String → ℝ) : Phase ℂ where
  u x := halfExp (angleValue θ x)
  zero := by simp
  add x y := by rw [map_add, halfExp_add]
  neg x := by rw [map_neg, halfExp_neg]

theorem standard_zeta (θ : String → ℝ) (n : Coeff.Index) :
    (standardPhase θ).u (piAngle (4 / n.val)) = Coeff.zeta n := by
  change halfExp _ = _
  rw [piAngle_eval]
  unfold halfExp Coeff.zeta
  push_cast
  congr 1
  ring

theorem standard_cyclotomic (θ : String → ℝ) : (standardPhase θ).Cyclotomic := by
  intro n
  rw [standard_zeta]
  exact Coeff.cyclotomic_model n

/-- Rational multiples of pi live in a finite stage, even with negative numerator. -/
def piUnit (q : ℚ) : Coeff.A := by
  let v := halfExp ((q : ℝ) * π)
  have eq : v = exp (2 * π * I * ((q / 4 : ℚ) : ℂ)) := by
    unfold v halfExp
    push_cast
    congr 1
    ring
  let n : Coeff.Index := ⟨(q/4).den, (q/4).den_pos⟩
  refine ⟨v, Coeff.mem_union.mpr ⟨n,Coeff.root_mem n ?_⟩⟩
  rw [eq]
  exact (Complex.isPrimitiveRoot_exp_rat (q/4)).pow_eq_one

def monomial (a : Affine) : GroupRing := AddMonoidAlgebra.single a.2 (piUnit a.1)

theorem monomial_add (a b : Affine) : monomial (a+b) = monomial a * monomial b := by
  unfold monomial
  rw [AddMonoidAlgebra.single_mul_single]
  congr 1
  apply Subtype.ext
  change halfExp (((a.1 + b.1 : ℚ) : ℝ) * π) =
    halfExp ((a.1 : ℝ)*π) * halfExp ((b.1 : ℝ)*π)
  rw [Rat.cast_add, add_mul, halfExp_add]

def character (θ : String → ℝ) : Multiplicative Exponents →* ℂ where
  toFun g := halfExp (Finsupp.linearCombination ℚ (values θ) g.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [halfExp_add]

def scalarIncl : Coeff.A →+* ℂ := Coeff.union.val.toRingHom

def specialize (θ : String → ℝ) : GroupRing →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom scalarIncl (character θ)
    fun _ _ => Commute.all _ _

theorem specialize_monomial (θ : String → ℝ) (a : Affine) :
    specialize θ (monomial a) = (standardPhase θ).u a := by
  unfold monomial specialize
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change halfExp ((a.1 : ℝ) * π) * halfExp _ = halfExp (a.1 • Real.pi + _)
  rw [Rat.smul_def, halfExp_add]
  rfl

theorem thirds (x : Affine) : monomial ((1/3 : ℚ) • x) * monomial ((2/3 : ℚ) • x) =
    monomial x := by
  rw [← monomial_add, ← add_smul]
  norm_num

end LLVQM.IR
