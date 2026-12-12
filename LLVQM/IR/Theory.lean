import Std

/-! Single-sorted finite-arity operations. An equation is data, not a Lean declaration. -/
namespace LLVQM.IR

inductive Symbol : Nat → Type where
  | zero : Symbol 0
  | one : Symbol 0
  | neg : Symbol 1
  | adj : Symbol 1
  | add : Symbol 2
  | mul : Symbol 2
  | half : Symbol 0
  | phase (pi : Rat) (exponents : List (String × Rat)) : Symbol 0
  | named (name : String) (arity : Nat) : Symbol arity
  deriving DecidableEq

inductive Term (n : Nat) where
  | var (i : Fin n)
  | app {k : Nat} (f : Symbol k) (args : Fin k → Term n)

abbrev Interpretation (A : Type) := ∀ {k}, Symbol k → (Fin k → A) → A

namespace Term
variable {n m l : Nat} {A : Type}

/-- Decidable comparison only for raw syntax, never for the equational quotient. -/
def eqDec : (a b : Term n) → Decidable (a = b)
  | .var i, .var j => decidable_of_iff (i = j) (by simp)
  | .var _, .app _ _ => isFalse (by intro h; cases h)
  | .app _ _, .var _ => isFalse (by intro h; cases h)
  | @app _ k f xs, @app _ l g ys =>
    if e : k = l then
      (by
        subst l
        letI : ∀ i, Decidable (xs i = ys i) := fun i => eqDec (xs i) (ys i)
        exact decidable_of_iff (f = g ∧ ∀ i, xs i = ys i)
          ⟨fun ⟨hf,hx⟩ => by rw [hf,funext hx], fun h => by cases h; exact ⟨rfl,fun _ => rfl⟩⟩)
    else isFalse (by intro h; cases h; exact e rfl)
termination_by structural a => a

instance : DecidableEq (Term n) := eqDec

def subst (σ : Fin n → Term m) : Term n → Term m
  | var i => σ i
  | app f xs => app f fun i => subst σ (xs i)

def eval (I : Interpretation A) (ρ : Fin n → A) : Term n → A
  | var i => ρ i
  | app f xs => I f fun i => eval I ρ (xs i)

@[simp] theorem subst_id (t : Term n) : t.subst var = t := by
  induction t with
  | var => rfl
  | app f xs ih => simp [subst, funext ih]

theorem subst_comp (t : Term n) (σ : Fin n → Term m) (τ : Fin m → Term l) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t with
  | var => rfl
  | app f xs ih => simp [subst, funext ih]

theorem eval_subst (t : Term n) (I : Interpretation A) (ρ : Fin m → A) (σ : Fin n → Term m) :
    (t.subst σ).eval I ρ = t.eval I (fun i => (σ i).eval I ρ) := by
  induction t with
  | var => rfl
  | app f xs ih => simp [subst, eval, funext ih]

def const (s : String) : Term n := .app (.named s 0) Fin.elim0
def bin (f : Symbol 2) (x y : Term n) : Term n :=
  .app f fun i => if i = 0 then x else y
instance : Add (Term n) := ⟨bin .add⟩
instance : Mul (Term n) := ⟨bin .mul⟩
instance : Neg (Term n) := ⟨fun x => .app .neg fun _ => x⟩
instance : One (Term n) := ⟨.app .one Fin.elim0⟩
instance : Zero (Term n) := ⟨.app .zero Fin.elim0⟩
end Term

structure Theory where
  law : ∀ {n : Nat}, Term n → Term n → Prop

structure Model (T : Theory) (A : Type) where
  interp : Interpretation A
  satisfies : ∀ {n} {t u : Term n}, T.law t u → ∀ ρ, t.eval interp ρ = u.eval interp ρ

inductive Derives (T : Theory) : {n : Nat} → Term n → Term n → Prop
  | given {n} {a b : Term n} (h : T.law a b) : Derives T a b
  | refl {n} (t : Term n) : Derives T t t
  | symm {n} {a b : Term n} (h : Derives T a b) : Derives T b a
  | trans {n} {a b c : Term n} (h : Derives T a b) (k : Derives T b c) : Derives T a c
  | app {n k} (f : Symbol k) {x y : Fin k → Term n}
      (h : ∀ i, Derives T (x i) (y i)) : Derives T (.app f x) (.app f y)
  | subst {n m} {a b : Term n} (h : Derives T a b) (σ : Fin n → Term m) :
      Derives T (a.subst σ) (b.subst σ)

variable {T : Theory} {A : Type} {n m : Nat}

theorem derivation_sound (M : Model T A) {x y : Term n} (d : Derives T x y) :
    ∀ ρ, x.eval M.interp ρ = y.eval M.interp ρ := by
  induction d with
  | given h => exact M.satisfies h
  | refl => exact fun _ => rfl
  | symm _ ih => exact fun ρ => (ih ρ).symm
  | trans _ _ ih jh => exact fun ρ => (ih ρ).trans (jh ρ)
  | app f _ ih =>
    intro ρ
    exact congrArg (M.interp f) (funext fun i => ih i ρ)
  | subst _ σ ih =>
    intro ρ
    rw [Term.eval_subst, Term.eval_subst]
    apply ih

theorem subst_congr (t : Term n) {σ τ : Fin n → Term m}
    (h : ∀ i : Fin n, Derives T (σ i) (τ i)) : Derives T (t.subst σ) (t.subst τ) := by
  induction t with
  | var i => exact h i
  | app f _ ih => exact .app f ih

end LLVQM.IR
