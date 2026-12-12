import LLVQM.IR.Semantics

/-! A Lean proof can discharge pending requirements for exactly the elaborated
    presentation and circuit. A proof of existence remains a separate witness. -/
noncomputable section
namespace LLVQM.IR
open LLVQM.Quantum Matrix

variable {p : Program} {s : String} {R : Type} [CommRing R] [StarRing R]

/-- Equational theory of the coefficient assignments of a program. This adds
    the ambient ring laws and the consequences of all chosen feature imports
    to the explicitly presented equations. -/
def Program.coefficientTheory (p : Program) : Theory where
  law {n} a b := ∀ (S : Type) [CommRing S] [StarRing S] (m : Assignment p S),
    ∀ ρ : Fin n → S, a.eval m.interp ρ = b.eval m.interp ρ

theorem Program.includes_declared {n} {a b : Term n} (law : p.declared.law a b) :
    p.coefficientTheory.law a b := fun _ _ _ m => m.laws law

def Assignment.coefficientModel (m : Assignment p R) : Model p.coefficientTheory R :=
  ⟨m.interp, fun law => law R m⟩

theorem Assignment.coefficient_preserves (m : Assignment p R) :
    CategoryTheory.Limits.PreservesFiniteProducts (evalFunctor m.coefficientModel) :=
  eval_preservesFiniteProducts _

/-- This stage leaves all coefficient obligations open. -/
def pending (s : String) : Except String Program := do
  let ls ← parse s
  return (← scan {} ls).val

theorem pending_sound (h : pending s = .ok p) :
    ∃ ls, Grammar s ls ∧ Elaborates {} ls p := by
  unfold pending at h
  cases he : parse s with
  | error => rw [he] at h; cases h
  | ok ls =>
    refine ⟨ls, parse_sound he, ?_⟩
    rw [he] at h
    cases hc : scan {} ls with
    | error => simp [hc, bind, Except.bind] at h
    | ok q => simp [hc, bind, Except.bind, pure, Except.pure] at h; subst p; exact q.property

structure Certified (s : String) (p : Program) : Prop where
  source : ∃ ls, Grammar s ls ∧ Elaborates {} ls p
  obligations : Discharged p

theorem certify (h : pending s = .ok p) (proof : Discharged p) : Certified s p :=
  ⟨pending_sound h, proof⟩

theorem read_certified (h : read s = .ok p) : Certified s p := by
  obtain ⟨ls,grammar,valid⟩ := frontend_sound h
  exact ⟨⟨ls, grammar, valid.1⟩, valid.discharged⟩

theorem Certified.unitary (h : Certified s p) (m : Assignment p R) :
    circuit m.data p.qubits.length p.code ∈ unitaryGroup _ R :=
  circuit_unitary _ _ _ (h.obligations R m)

/-- Arbitrary derivations work even when the executable checker does not
    recognize the user's particular equations. -/
theorem hadamard_of_derivations
    (fixed : Derives p.declared (adj p.coeffH) p.coeffH)
    (norm : Derives p.declared ((1+1)*p.coeffH*p.coeffH) 1)
    (m : Assignment p R) : HadamardLaw m.data.h := by
  refine ⟨derivation_sound m.model fixed Fin.elim0, ?_⟩
  have e := derivation_sound m.model norm Fin.elim0
  change (1+1) * m.data.h * m.data.h = 1 at e
  simpa only [one_add_one_eq_two] using e

end LLVQM.IR
