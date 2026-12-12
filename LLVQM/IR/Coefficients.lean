module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A concrete directed colimit in ℂ. Compatibility of a cocone need only
    be supplied for divisibility, even if two stages happen to coincide. -/
@[expose] public section
noncomputable section
namespace LLVQM.IR.Coeff
open Complex
open scoped Real

abbrev Index := {n : ℕ // 0 < n}
instance : Inhabited Index := ⟨⟨1, by decide⟩⟩
def zeta (n : Index) : ℂ := exp (2 * π * I / n.val)
def stage (n : Index) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {(2 : ℂ)⁻¹, zeta n}

theorem primitive (n : Index) : IsPrimitiveRoot (zeta n) n.val :=
  Complex.isPrimitiveRoot_exp _ n.property.ne'

theorem cyclotomic_model (n : Index) : (Polynomial.cyclotomic n.val ℂ).IsRoot (zeta n) :=
  (primitive n).isRoot_cyclotomic n.property

theorem zeta_mem (n : Index) : zeta n ∈ stage n :=
  Algebra.subset_adjoin (by simp)

theorem half_mem (n : Index) : (2 : ℂ)⁻¹ ∈ stage n :=
  Algebra.subset_adjoin (by simp)

theorem root_mem (n : Index) {x : ℂ} (h : x ^ n.val = 1) : x ∈ stage n := by
  let : NeZero n.val := ⟨n.property.ne'⟩
  obtain ⟨k, _, rfl⟩ := (primitive n).eq_pow_of_pow_eq_one h
  exact (stage n).pow_mem (zeta_mem n) k

theorem star_mem_stage (n : Index) {x : ℂ} (hx : x ∈ stage n) :
    star x ∈ stage n := by
  refine Algebra.adjoin_induction (R := ℤ) (s := {(2 : ℂ)⁻¹, zeta n})
    (p := fun x _ => star x ∈ stage n) ?_ ?_ ?_ ?_ hx
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simpa using half_mem n
    · apply root_mem
      rw [← star_pow, (primitive n).pow_eq_one, star_one]
  · intro r
    simp
  · intro a b _ _ ha hb
    rw [star_add]
    exact (stage n).add_mem ha hb
  · intro a b _ _ ha hb
    rw [star_mul]
    exact (stage n).mul_mem hb ha

theorem zeta_map (n m : Index) (k : ℕ) (h : m.val = n.val * k) :
    zeta m ^ k = zeta n := by
  have hn : (n.val : ℂ) ≠ 0 := by exact_mod_cast n.property.ne'
  have hk : (k : ℂ) ≠ 0 := by
    have hk : k ≠ 0 := by intro e; exact m.property.ne' (by rw [h,e,mul_zero])
    exact_mod_cast hk
  unfold zeta
  rw [← exp_nat_mul, h, Nat.cast_mul]
  congr 1
  field_simp

theorem stage_le {n m : Index} (h : n.val ∣ m.val) : stage n ≤ stage m := by
  obtain ⟨k,hk⟩ := h
  refine Algebra.adjoin_le ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact half_mem m
  · rw [← zeta_map n m k hk]
    exact (stage m).pow_mem (zeta_mem m) k

theorem stage_map_comp {B : Type*} [CommRing B] {S T U : Subalgebra ℤ B}
    (h : S ≤ T) (g : T ≤ U) :
    (Subalgebra.inclusion g).comp (Subalgebra.inclusion h) =
    Subalgebra.inclusion (h.trans g) := by
  apply AlgHom.ext
  intro x
  rfl

theorem common (n m : Index) : ∃ k : Index, n.val ∣ k.val ∧ m.val ∣ k.val :=
  ⟨⟨n.val*m.val, Nat.mul_pos n.property m.property⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

theorem directed : Directed (· ≤ ·) stage := by
  intro n m
  obtain ⟨k, hn, hm⟩ := common n m
  exact ⟨k, stage_le hn, stage_le hm⟩

def union : Subalgebra ℤ ℂ := ⨆ i, stage i

theorem mem_union {x : ℂ} : x ∈ union ↔ ∃ n, x ∈ stage n := by
  change x ∈ (↑(iSup stage) : Set ℂ) ↔ _
  rw [Subalgebra.coe_iSup_of_directed directed, Set.mem_iUnion]
  rfl

def A : StarSubalgebra ℤ ℂ where
  __ := union
  star_mem' := by
    intro x hx
    obtain ⟨n,h⟩ := mem_union.mp hx
    exact mem_union.mpr ⟨n, star_mem_stage n h⟩

theorem exists_common_stage (s : Finset A) : ∃ n, ∀ x ∈ s, (x : ℂ) ∈ stage n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨default, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨i,hi⟩ := mem_union.mp x.property
    obtain ⟨j,hj⟩ := ih
    obtain ⟨n,hin,hjn⟩ := directed i j
    refine ⟨n, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hin hi
    · exact hjn (hj y hy)

def inc (n : Index) : stage n →ₐ[ℤ] union := Subalgebra.inclusion (le_iSup stage n)

private theorem directed_union {D B : Type*} [CommRing D] [CommRing B]
    (K : Index → Subalgebra ℤ D) (mono : ∀ {n m : Index}, n.val ∣ m.val → K n ≤ K m)
    (dir : Directed (· ≤ ·) K) (f : ∀ n, K n →ₐ[ℤ] B)
    (hf : ∀ n m (h : n.val ∣ m.val), f n = (f m).comp (Subalgebra.inclusion (mono h))) :
    ∃! g : (⨆ i, K i : Subalgebra ℤ D) →ₐ[ℤ] B,
      ∀ n, g.comp (Subalgebra.inclusion (le_iSup K n)) = f n := by
  have compat : ∀ n m (h : K n ≤ K m),
      f n = (f m).comp (Subalgebra.inclusion h) := by
    intro n m h
    obtain ⟨k, hn, hm⟩ := common n m
    rw [hf n k hn, hf m k hm, AlgHom.comp_assoc, stage_map_comp]
  let g := Subalgebra.iSupLift K dir f compat (iSup K) le_rfl
  have hg : ∀ n, g.comp (Subalgebra.inclusion (le_iSup K n)) = f n :=
    fun n => Subalgebra.iSupLift_comp_inclusion K (le_iSup K n)
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  apply AlgHom.ext
  intro x
  have hx : x.val ∈ (↑(iSup K) : Set D) := x.property
  rw [Subalgebra.coe_iSup_of_directed dir, Set.mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  exact DFunLike.congr_fun ((hg' n).trans (hg n).symm) (⟨x.val,hn⟩ : K n)

theorem colimit {B : Type*} [CommRing B] (f : ∀ n, stage n →ₐ[ℤ] B)
    (hf : ∀ n m (h : n.val ∣ m.val), f n = (f m).comp (Subalgebra.inclusion (stage_le h))) :
    ∃! g : union →ₐ[ℤ] B, ∀ n, g.comp (inc n) = f n :=
  directed_union stage stage_le directed f hf

def eighth : Index := ⟨8, by decide⟩
def sixteenth : Index := ⟨16, by decide⟩

theorem hadamard_coeff :
    (zeta eighth + star (zeta eighth)) * (2 : ℂ)⁻¹ = ↑(Real.sqrt (1/2)) := by
  have eq : zeta eighth = exp ((π / 4 : ℝ) * I) := by
    unfold zeta eighth
    push_cast
    congr 1
    ring
  rw [eq, Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← neg_mul,
    ← div_eq_mul_inv]
  rw [← Complex.cos]
  rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have h : Real.sqrt 2 / 2 = Real.sqrt (1/2) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2), Real.sqrt_nonneg 2, Real.sqrt_nonneg (1/2)]
  rw [h]

theorem hadamard_mem : (↑(Real.sqrt (1/2)) : ℂ) ∈ stage eighth := by
  rw [← hadamard_coeff]
  exact (stage _).mul_mem ((stage _).add_mem (zeta_mem _) (star_mem_stage _ (zeta_mem _))) (half_mem _)

theorem hadamard_mem_sixteenth : (↑(Real.sqrt (1/2)) : ℂ) ∈ stage sixteenth :=
  stage_le (show eighth.val ∣ sixteenth.val by decide) hadamard_mem

end LLVQM.IR.Coeff
