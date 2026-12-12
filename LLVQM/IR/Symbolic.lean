import LLVQM.IR.Map

/-! Exact symbolic evaluation in the group ring over the cyclotomic colimit.
    The involution conjugates each coefficient and negates its exponent. -/
noncomputable section
namespace LLVQM.IR
open AddMonoidAlgebra

def constant : Coeff.A →+* GroupRing := singleZeroRingHom

private def reverseExponent : Multiplicative Exponents →* GroupRing where
  toFun g := single (-g.toAdd) 1
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' x y := by simp [single_mul_single, add_comm]

def dagger : GroupRing →+* GroupRing :=
  liftNCRingHom (constant.comp (starRingEnd Coeff.A)) reverseExponent
    fun _ _ => Commute.all _ _

theorem dagger_single (a : Exponents) (c : Coeff.A) :
    dagger (single a c) = single (-a) (star c) := by
  rw [dagger, liftNCRingHom_single]
  change single 0 (star c) * single (-a) (1 : Coeff.A) = _
  rw [single_mul_single, zero_add, mul_one]

theorem dagger_involutive : Function.Involutive dagger := by
  have h : dagger.comp dagger = RingHom.id GroupRing := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro x <;>
      simp only [RingHom.comp_apply, dagger_single, neg_neg, star_star, RingHom.id_apply]
  exact fun x => DFunLike.congr_fun h x

scoped instance : StarRing GroupRing where
  star := dagger
  star_involutive := dagger_involutive
  star_mul a b := (map_mul dagger a b).trans (mul_comm _ _)
  star_add := map_add dagger

theorem star_constant (c : Coeff.A) : star (constant c) = constant (star c) := by
  change dagger (single 0 c) = single 0 _
  rw [dagger_single, neg_zero]

theorem specialize_constant (θ : String → ℝ) (c : Coeff.A) :
    specialize θ (constant c) = scalarIncl c := by
  change specialize θ (single 0 c) = _
  rw [specialize, liftNCRingHom_single, show Multiplicative.ofAdd (0 : Exponents) = 1 from rfl,
    map_one, mul_one]

theorem specialize_star (θ : String → ℝ) (x : GroupRing) :
    specialize θ (star x) = star (specialize θ x) := by
  have h : (specialize θ).comp dagger = (starRingEnd ℂ).comp (specialize θ) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      change specialize θ (star (constant c)) = star (specialize θ (constant c))
      rw [star_constant, specialize_constant, specialize_constant]
      rfl
    · intro a
      change specialize θ (dagger (single a 1)) = star (specialize θ (single a 1))
      rw [dagger_single, star_one, specialize, liftNCRingHom_single, liftNCRingHom_single,
        map_one, one_mul, one_mul]
      change halfExp (Finsupp.linearCombination ℚ (values θ) (-a)) =
        star (halfExp (Finsupp.linearCombination ℚ (values θ) a))
      rw [map_neg, halfExp_neg]
  exact DFunLike.congr_fun h x

theorem monomial_neg (x : Affine) : monomial (-x) = star (monomial x) := by
  change single (-x.2) (piUnit (-x.1)) = dagger (single x.2 (piUnit x.1))
  rw [dagger_single]
  congr 1
  apply Subtype.ext
  change halfExp (((-x.1 : ℚ) : ℝ) * Real.pi) = star (halfExp ((x.1 : ℝ) * Real.pi))
  rw [Rat.cast_neg, neg_mul, halfExp_neg]

def formalPhase : Phase GroupRing where
  u := monomial
  zero := by
    rw [monomial, AddMonoidAlgebra.one_def]
    have e : piUnit 0 = 1 := by
      apply Subtype.ext
      change halfExp (((0 : ℚ) : ℝ) * Real.pi) = 1
      simp
    exact congrArg (single (0 : Exponents)) e
  add := monomial_add
  neg := monomial_neg

theorem incl_pi (n : Coeff.Index) :
    scalarIncl (piUnit (4/n.val)) = Coeff.zeta n := by
  rw [← standard_zeta (fun _ => 0) n]
  change _ = halfExp _
  rw [piAngle_eval]
  rfl

theorem pi_quarter : monomial (piAngle (1/4)) =
    constant ⟨Coeff.zeta Coeff.sixteenth,
      Coeff.mem_union.mpr ⟨_, Coeff.zeta_mem Coeff.sixteenth⟩⟩ := by
  apply congrArg constant
  apply Subtype.ext
  have e := incl_pi Coeff.sixteenth
  rw [show (4 / Coeff.sixteenth.val : ℚ) = 1/4 by change (4 / (16:ℕ) : ℚ) = 1/4; norm_num] at e
  exact e

theorem formal_cyclotomic : formalPhase.Cyclotomic := by
  intro n
  have h : (Polynomial.cyclotomic n.val Coeff.A).IsRoot (piUnit (4/n.val)) := by
    apply Subtype.ext
    change scalarIncl (Polynomial.eval _ _) = 0
    rw [← Polynomial.eval_map_apply, Polynomial.map_cyclotomic, incl_pi]
    exact Coeff.cyclotomic_model n
  have hc := h.map constant
  rw [Polynomial.map_cyclotomic] at hc
  exact hc

def hCoeff : Coeff.A := ⟨_, Coeff.mem_union.mpr ⟨_, Coeff.hadamard_mem⟩⟩
def halfCoeff : Coeff.A := ⟨_, Coeff.mem_union.mpr ⟨_, Coeff.half_mem Coeff.eighth⟩⟩

def formal : Scalars GroupRing := ⟨formalPhase, constant hCoeff, constant halfCoeff⟩

theorem formal_supports (f : Feature) : formal.supports f := by
  cases f with
  | phase => trivial
  | cyclotomic => exact formal_cyclotomic
  | hadamard =>
    have H : HadamardLaw (standard (fun _ => 0)).h :=
      standard_supports _ .hadamard
    have hs : star hCoeff = hCoeff := Subtype.ext H.fixed
    have hn : 2 * hCoeff * hCoeff = 1 := Subtype.ext H.norm
    constructor
    · exact (star_constant hCoeff).trans (congrArg constant hs)
    · simpa [formal, map_ofNat] using congrArg constant hn
  | half =>
    have H : 2 * (standard (fun _ => 0)).half = 1 ∧
        star (standard (fun _ => 0)).half = (standard (fun _ => 0)).half :=
      standard_supports _ .half
    have hs : star halfCoeff = halfCoeff := Subtype.ext H.2
    have hn : 2 * halfCoeff = 1 := Subtype.ext H.1
    exact ⟨by simpa [formal, map_ofNat] using congrArg constant hn,
      (star_constant halfCoeff).trans (congrArg constant hs)⟩

namespace Exact
open Matrix

variable (θ : String → ℝ)

theorem map_spin (a : Affine) : specialize θ (spin formal a) = spin (standard θ) a :=
  specialize_monomial θ a
theorem map_h : specialize θ formal.h = (standard θ).h := specialize_constant θ hCoeff
theorem map_half : specialize θ formal.half = (standard θ).half := specialize_constant θ halfCoeff

set_option maxHeartbeats 900000 in
theorem specialize_gate (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    (specialize θ).mapMatrix (gate formal n g as qs) = gate (standard θ) n g as qs :=
  map_gate _ _ _ (map_spin θ) (map_h θ) (map_half θ) n g as qs

theorem gate_eval_symbolic (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    (specialize θ).mapMatrix (gate formal n g as qs) =
      (Quantum.gate n g (as.map (angleValue θ)) qs).val := by
  rw [specialize_gate, gate_eval_complex]

theorem specialize_circuit (n : ℕ) (cs : List Call) :
    (specialize θ).mapMatrix (circuit formal n cs) = circuit (standard θ) n cs :=
  map_circuit _ _ _ (map_spin θ) (map_h θ) (map_half θ) n cs

theorem rz_add {R : Type} [CommRing R] [StarRing R] (d : Scalars R) (x y : Affine) :
    rz d x * rz d y = rz d (x + y) := by
  unfold rz phases spin
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  cases i <;> simp [d.phase.add, mul_comm]

theorem rz_thirds (x : Affine) :
    rz formal ((2/3 : ℚ) • x) * rz formal ((1/3 : ℚ) • x) = rz formal x := by
  rw [rz_add, ← add_smul]
  norm_num

theorem controlled_phase (x : Affine) :
    (specialize θ).mapMatrix (gate formal 2 .cp [x] [0,1]) =
      (Quantum.gate 2 .cp [angleValue θ x] [0,1]).val :=
  gate_eval_symbolic θ _ _ _ _

theorem specialize_readout (p : Program) (out : List Bool) :
    specialize θ (readoutWeight formal p out).val =
      (readoutWeight (standard θ) p out).val :=
  map_readout _ _ _ p out (specialize_star θ) (specialize_circuit θ _ _)

end Exact

/-- Standard assignments exist whenever the input adds no equations or custom
    binding. Extra operation symbols may be interpreted by constant functions. -/
def baseAssignment (p : Program) (noLaws : p.laws = []) (defaultH : p.hTerm = ["h"])
    {R : Type} [CommRing R] [StarRing R] (d : Scalars R) (all : ∀ f, d.supports f) :
    Assignment p R where
  symbols := fun _ _ _ => d.h
  phase := d.phase
  half := d.half
  laws := by
    intro n a b h
    obtain ⟨e,he,_⟩ := h
    simp [noLaws] at he
  features := by
    intro f _
    unfold Program.coeffH
    rw [defaultH]
    exact all f

theorem base_realizable {p : Program} (noLaws : p.laws = []) (defaultH : p.hTerm = ["h"]) :
    p.Realizable :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance,
    ⟨baseAssignment p noLaws defaultH (standard (fun _ => 0)) (standard_supports _)⟩⟩

theorem contradiction_unrealizable {p : Program}
    (bad : p.declared.law (0 : Term 0) 1) : ¬p.Realizable := by
  rintro ⟨S,inst,st,nt,⟨m⟩⟩
  exact zero_ne_one (m.laws bad Fin.elim0 : (0:S) = 1)

end LLVQM.IR
