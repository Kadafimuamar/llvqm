import LLVQM.IR.Theory
import LLVQM.IR.MathImports

/-! The syntactic category. Each arrow n → m is m equivalence classes of
    terms in n variables. Products concatenate finite contexts. -/
noncomputable section
namespace LLVQM.IR
open CategoryTheory CategoryTheory.Limits

def congruence (T : Theory) (n : ℕ) : Setoid (Term n) where
  r := Derives T
  iseqv := ⟨Derives.refl, Derives.symm, Derives.trans⟩

abbrev QTerm (T : Theory) (n : ℕ) := Quotient (congruence T n)
variable {T : Theory} {A : Type} {n m k : ℕ}

def cls (T : Theory) (t : Term n) : QTerm T n := Quotient.mk _ t

def plug (σ : Fin n → QTerm T m) : QTerm T n → QTerm T m :=
  Quotient.lift (fun t => cls T (t.subst fun i => (σ i).out))
    fun _ _ d => Quotient.sound (Derives.subst d _)

def proj (T : Theory) (i : Fin n) : QTerm T n := cls T (.var i)

@[simp] theorem plug_proj (σ : Fin n → QTerm T m) (i : Fin n) :
    plug σ (proj T i) = σ i := Quotient.out_eq _

@[simp] theorem plug_id (t : QTerm T n) : plug (proj T) t = t := by
  refine Quotient.inductionOn t fun a => ?_
  change cls T (a.subst fun i => (proj T i).out) = cls T a
  conv => rhs; rw [← a.subst_id]
  exact Quotient.sound (subst_congr a fun i => Quotient.exact (Quotient.out_eq (proj T i)))

theorem plug_plug (σ : Fin n → QTerm T m) (τ : Fin m → QTerm T k) (t : QTerm T n) :
    plug τ (plug σ t) = plug (fun i => plug τ (σ i)) t := by
  refine Quotient.inductionOn t fun a => ?_
  change cls T ((a.subst fun i => (σ i).out).subst fun j => (τ j).out) =
    cls T (a.subst fun i => (plug τ (σ i)).out)
  rw [Term.subst_comp]
  apply Quotient.sound
  apply subst_congr
  intro i
  apply Quotient.exact (s := congruence T k)
  exact (congrArg (plug τ) (Quotient.out_eq (σ i))).trans (Quotient.out_eq _).symm

structure Context (T : Theory) where
  size : ℕ

instance : SmallCategory (Context T) where
  Hom x y := Fin y.size → QTerm T x.size
  id _ := proj T
  comp f g := fun i => plug f (g i)
  id_comp f := funext fun i => plug_id (f i)
  comp_id f := funext fun i => plug_proj f i
  assoc f g h := funext fun i => (plug_plug g f (h i)).symm

def qEval (M : Model T A) (ρ : Fin n → A) : QTerm T n → A :=
  Quotient.lift (Term.eval M.interp ρ) fun _ _ d => derivation_sound M d ρ

theorem eval_plug (M : Model T A) (ρ : Fin m → A) (σ : Fin n → QTerm T m)
    (t : QTerm T n) : qEval M ρ (plug σ t) = qEval M (fun i => qEval M ρ (σ i)) t := by
  refine Quotient.inductionOn t fun a => ?_
  change (a.subst fun i => (σ i).out).eval M.interp ρ = a.eval M.interp _
  rw [Term.eval_subst]
  exact congrArg (fun e => a.eval M.interp e)
    (funext fun i => congrArg (qEval M ρ) (Quotient.out_eq (σ i)))

abbrev evalFunctor (M : Model T A) : Context T ⥤ Type where
  obj x := Fin x.size → A
  map f := ↾fun ρ i => qEval M ρ (f i)
  map_id _ := rfl
  map_comp f g := by
    ext ρ i
    exact eval_plug M ρ f (g i)

namespace Context

def emptyTerminal (T : Theory) : IsTerminal (⟨0⟩ : Context T) :=
  IsTerminal.ofUniqueHom (fun _ => fun i => Fin.elim0 i)
    fun _ _ => funext fun i => Fin.elim0 i

def left (T : Theory) (n m : ℕ) : (⟨n + m⟩ : Context T) ⟶ ⟨n⟩ :=
  fun i => proj T (Fin.castAdd m i)

def right (T : Theory) (n m : ℕ) : (⟨n + m⟩ : Context T) ⟶ ⟨m⟩ :=
  fun i => proj T (Fin.natAdd n i)

def binaryLimit (T : Theory) (n m : ℕ) :
    IsLimit (BinaryFan.mk (left T n m) (right T n m)) := by
  refine BinaryFan.isLimitMk (fun s => Fin.append s.fst s.snd) ?_ ?_ ?_
  · intro s
    funext i
    exact (plug_proj _ _).trans (Fin.append_left s.fst s.snd i)
  · intro s
    funext i
    exact (plug_proj _ _).trans (Fin.append_right s.fst s.snd i)
  · intro s f hf hg
    funext i
    refine Fin.addCases (m := n) (n := m) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (plug_proj f (Fin.castAdd m j)).symm.trans (congrFun hf j)
    · intro j
      rw [Fin.append_right]
      exact (plug_proj f (Fin.natAdd n j)).symm.trans (congrFun hg j)

variable {d : ℕ} (F : Discrete (Fin d) ⥤ Context T)

abbrev Index := Σ j : Fin d, Fin (F.obj ⟨j⟩).size

def offset : Index F ≃ Fin (Fintype.card (Index F)) := Fintype.equivFin _

/-- A witness for a product of any finite family, including the empty one. -/
abbrev product : Cone F where
  pt := ⟨Fintype.card (Index F)⟩
  π := Discrete.natTrans fun j i => proj T (offset F ⟨j.as, i⟩)

def bundle (s : Cone F) (ji : Index F) : QTerm T s.pt.size := s.π.app ⟨ji.1⟩ ji.2

def productLimit : IsLimit (product F) where
  lift s := fun i => bundle F s ((offset F).symm i)
  fac s j := by
    cases j
    funext i
    change plug _ (proj T _) = _
    rw [plug_proj]
    exact congrArg (bundle F s) ((offset F).symm_apply_apply _)
  uniq s f h := by
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := (offset F).surjective i
    have eq := congrFun (h ⟨j⟩) k
    change plug f (proj T _) = _ at eq
    rw [plug_proj] at eq
    exact eq.trans (congrArg (bundle F s)
      ((offset F).symm_apply_apply ⟨j,k⟩).symm)

instance (T : Theory) : HasFiniteProducts (Context T) :=
  ⟨fun _ => ⟨fun F => ⟨⟨⟨product F, productLimit F⟩⟩⟩⟩⟩

def mappedLimit (M : Model T A) : IsLimit ((evalFunctor M).mapCone (product F)) where
  lift s := ↾fun x i =>
    let ji := (offset F).symm i
    s.π.app ⟨ji.1⟩ x ji.2
  fac s j := by
    cases j
    ext x
    funext i
    change (fun ji : Index F => s.π.app ⟨ji.1⟩ x ji.2) ((offset F).symm (offset F _)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  uniq s f h := by
    ext x
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := (offset F).surjective i
    have eq := congrFun (ConcreteCategory.congr_hom (h ⟨j⟩) x) k
    change f x _ = (fun ji : Index F => s.π.app ⟨ji.1⟩ x ji.2)
      ((offset F).symm (offset F ⟨j,k⟩))
    rw [Equiv.symm_apply_apply]
    exact eq

end Context

theorem eval_preservesFiniteProducts (M : Model T A) : PreservesFiniteProducts (evalFunctor M) :=
  ⟨fun _ => ⟨fun {F} => preservesLimit_of_preserves_limit_cone
    (Context.productLimit F) (Context.mappedLimit F M)⟩⟩

end LLVQM.IR
