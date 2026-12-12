import LLVQM.IR.Certification

/-! The ring of closed coefficient terms. Every element is an arrow 0 → 1
    of the term category. Equality can be checked by evaluation in every
    assignment because coefficientTheory includes all such identities. -/
noncomputable section
namespace LLVQM.IR
open CategoryTheory

structure Closed (p : Program) where
  term : QTerm p.coefficientTheory 0

namespace Closed
variable {p : Program} {R : Type} [CommRing R] [StarRing R]

def ofTerm (t : Term 0) : Closed p := ⟨cls _ t⟩
def arrow (t : Closed p) : (⟨0⟩ : Context p.coefficientTheory) ⟶ ⟨1⟩ := fun _ => t.term

def value (m : Assignment p R) (t : Closed p) : R :=
  (evalFunctor m.coefficientModel).map t.arrow Fin.elim0 0

theorem value_of (m : Assignment p R) (t : Term 0) :
    value m (ofTerm t) = t.eval m.interp Fin.elim0 := rfl

theorem out_value (m : Assignment p R) (x : Closed p) :
    x.term.out.eval m.interp Fin.elim0 = value m x :=
  congrArg (qEval m.coefficientModel Fin.elim0) (Quotient.out_eq x.term)

@[ext] theorem ext {x y : Closed p}
    (h : ∀ (S : Type) [CommRing S] [StarRing S] (m : Assignment p S), value m x = value m y) :
    x = y := by
  suffices x.term = y.term by cases x; cases y; congr
  rw [← Quotient.out_eq x.term, ← Quotient.out_eq y.term]
  apply Quotient.sound
  apply Derives.given
  intro S _ _ m ρ
  have eq : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [eq, out_value, out_value, h S m]

instance : Zero (Closed p) := ⟨ofTerm 0⟩
instance : One (Closed p) := ⟨ofTerm 1⟩
instance : Add (Closed p) := ⟨fun x y => ofTerm (x.term.out + y.term.out)⟩
instance : Mul (Closed p) := ⟨fun x y => ofTerm (x.term.out * y.term.out)⟩
instance : Neg (Closed p) := ⟨fun x => ofTerm (-x.term.out)⟩
instance : Sub (Closed p) := ⟨fun x y => x + -y⟩
instance : Star (Closed p) := ⟨fun x => ofTerm (adj x.term.out)⟩
instance : SMul ℕ (Closed p) := ⟨nsmulRec⟩
instance : SMul ℤ (Closed p) := ⟨zsmulRec⟩
instance : Pow (Closed p) ℕ := ⟨fun x n => npowRec n x⟩
instance : NatCast (Closed p) := ⟨fun n => n • (1 : Closed p)⟩
instance : IntCast (Closed p) := ⟨fun n => n • (1 : Closed p)⟩

theorem value_add (m : Assignment p R) (x y : Closed p) :
    value m (x+y) = value m x + value m y :=
  congrArg₂ (· + ·) (out_value m x) (out_value m y)
theorem value_mul (m : Assignment p R) (x y : Closed p) :
    value m (x*y) = value m x * value m y :=
  congrArg₂ (· * ·) (out_value m x) (out_value m y)
theorem value_neg (m : Assignment p R) (x : Closed p) :
    value m (-x) = -value m x := congrArg Neg.neg (out_value m x)
theorem value_star (m : Assignment p R) (x : Closed p) :
    value m (star x) = star (value m x) := congrArg star (out_value m x)

private structure Point (p : Program) where
  carrier : Type
  [ring : CommRing carrier]
  [involution : StarRing carrier]
  model : Assignment p carrier

attribute [instance] Point.ring Point.involution

private def family (x : Closed p) (i : Point p) : i.carrier := value i.model x

private theorem injective : Function.Injective (family (p := p)) :=
  fun _ _ h => ext fun S _ _ m => congrFun h ⟨S, m⟩

private theorem add (x y : Closed p) : family (x+y) = family x + family y :=
  funext fun i => value_add i.model x y
private theorem mul (x y : Closed p) : family (x*y) = family x * family y :=
  funext fun i => value_mul i.model x y
private theorem neg (x : Closed p) : family (-x) = -family x :=
  funext fun i => value_neg i.model x

private theorem nat_smul (n : ℕ) (x : Closed p) : family (n • x) = n • family x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    change family (n • x + x) = _
    rw [add, ih, succ_nsmul]

private theorem int_smul (n : ℤ) (x : Closed p) : family (n • x) = n • family x := by
  cases n with
  | ofNat n =>
    change family (n • x) = Int.ofNat n • family x
    rw [nat_smul]; simp
  | negSucc n =>
    change family (-((n+1) • x)) = _
    rw [neg, nat_smul]
    simp; ring

instance : CommRing (Closed p) :=
  injective.commRing family rfl rfl add mul neg
    (fun x y => by change family (x + -y) = _; rw [add, neg, sub_eq_add_neg])
    nat_smul int_smul
    (fun x n => by
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih => change family (x^n * x) = _; rw [mul, ih, pow_succ])
    (fun n => by change family (n • (1 : Closed p)) = _; rw [nat_smul]; simp [show family (1 : Closed p) = 1 from rfl])
    (fun n => by change family (n • (1 : Closed p)) = _; rw [int_smul]; simp [show family (1 : Closed p) = 1 from rfl])

instance : StarRing (Closed p) :=
  injective.starRing family (fun x => funext fun i => value_star i.model x) add mul

def evaluate (m : Assignment p R) : Closed p →+* R where
  toFun := value m
  map_zero' := rfl
  map_one' := rfl
  map_add' := value_add m
  map_mul' := value_mul m

end Closed
end LLVQM.IR
