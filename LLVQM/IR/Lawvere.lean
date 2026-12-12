import LLVQM.IR.Closed
import LLVQM.IR.Map

/-! Construction of gate entries in the term category, followed by evaluation
    under any coefficient assignment. No nontrivial witness is assumed. -/
noncomputable section
namespace LLVQM.IR
open CategoryTheory Matrix Quantum

namespace Closed
variable {p : Program} {R : Type} [CommRing R] [StarRing R]

theorem evaluate_ext {x y : Closed p}
    (h : ∀ (S : Type) [CommRing S] [StarRing S] (m : Assignment p S),
      evaluate m x = evaluate m y) : x = y := ext h

def spin (a : Affine) : Closed p := ofTerm (Term.spin a)

@[simp] theorem eval_spin (m : Assignment p R) (a : Affine) :
    evaluate m (spin a) = m.phase.u a :=
  IR.eval_spin m.symbols m.phase.u m.half a (Fin.elim0 : Fin 0 → R)

@[simp] theorem eval_adjoint (m : Assignment p R) (x : Closed p) :
    evaluate m (star x) = star (evaluate m x) := value_star m x

def phase (p : Program) : Phase (Closed p) where
  u := spin
  zero := by
    apply evaluate_ext
    intro S _ _ m
    rw [eval_spin, m.phase.zero, map_one]
  add a b := by
    apply evaluate_ext
    intro S _ _ m
    rw [eval_spin, m.phase.add, map_mul, eval_spin, eval_spin]
  neg a := by
    apply evaluate_ext
    intro S _ _ m
    rw [eval_spin, m.phase.neg, eval_adjoint, eval_spin]

def scalars (p : Program) : Scalars (Closed p) :=
  ⟨phase p, ofTerm p.coeffH, ofTerm Term.half⟩

theorem eval_h (m : Assignment p R) : evaluate m (scalars p).h = m.data.h := rfl
theorem eval_half (m : Assignment p R) : evaluate m (scalars p).half = m.data.half := rfl
theorem eval_phase (m : Assignment p R) (a : Affine) :
    evaluate m (Exact.spin (scalars p) a) = Exact.spin m.data a := eval_spin m a

/-- Imported conditions are identities of closed terms. This includes every
    cyclotomic polynomial, even those whose index never occurs in the file. -/
theorem supports {f : Feature} (h : p.provides f) : (scalars p).supports f := by
  cases f with
  | phase => trivial
  | hadamard =>
    constructor
    · apply evaluate_ext
      intro S _ _ m
      rw [eval_adjoint, eval_h]
      exact (show HadamardLaw m.data.h from m.support h).fixed
    · apply evaluate_ext
      intro S _ _ m
      rw [map_mul, map_mul, map_ofNat, eval_h, map_one]
      exact (show HadamardLaw m.data.h from m.support h).norm
  | half =>
    constructor
    · apply evaluate_ext
      intro S _ _ m
      rw [map_mul, map_ofNat, eval_half, map_one]
      exact (show 2*m.data.half = 1 ∧ star m.data.half = m.data.half from m.support h).1
    · apply evaluate_ext
      intro S _ _ m
      rw [eval_adjoint, eval_half]
      exact (show 2*m.data.half = 1 ∧ star m.data.half = m.data.half from m.support h).2
  | cyclotomic =>
    intro n
    unfold Polynomial.IsRoot
    apply evaluate_ext
    intro S _ _ m
    rw [← Polynomial.eval_map_apply, Polynomial.map_cyclotomic, map_zero]
    have law : m.phase.Cyclotomic := m.support h
    exact (congrArg (Polynomial.eval · (Polynomial.cyclotomic n.val S))
      (eval_spin m _)).trans (law n)

theorem gate_eval (m : Assignment p R) (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    (evaluate m).mapMatrix (Exact.gate (scalars p) n g as qs) = Exact.gate m.data n g as qs :=
  Exact.map_gate _ _ _ (eval_phase m) (eval_h m) (eval_half m) n g as qs

theorem circuit_eval (m : Assignment p R) (n : ℕ) (cs : List Call) :
    (evaluate m).mapMatrix (circuit (scalars p) n cs) = circuit m.data n cs :=
  Exact.map_circuit _ _ _ (eval_phase m) (eval_h m) (eval_half m) n cs

/-- Every matrix entry is a single arrow 0 → 1, independent of the model. -/
theorem gate_entry (m : Assignment p R) (n : ℕ) (g : Gate) (as : List Affine)
    (qs : List ℕ) (i j : Basis n) :
    (evalFunctor m.coefficientModel).map
      (Exact.gate (scalars p) n g as qs i j).arrow Fin.elim0 0 =
        Exact.gate m.data n g as qs i j :=
  congrArg (fun M : Matrix (Basis n) (Basis n) R => M i j) (gate_eval m n g as qs)

private theorem map_heq {T : Theory} {F G : Context T ⥤ Type} (h : F = G)
    {X Y : Context T} (f : X ⟶ Y) : HEq (F.map f) (G.map f) := by cases h; rfl

theorem evaluate_eq_of_functor_eq {m m' : Assignment p R}
    (h : evalFunctor m.coefficientModel = evalFunctor m'.coefficientModel) :
    evaluate m = evaluate m' := by
  apply RingHom.ext
  intro x
  have hx := eq_of_heq (map_heq h x.arrow)
  exact congrArg (fun f : (Fin 0 → R) ⟶ (Fin 1 → R) => f Fin.elim0 0) hx

theorem gate_eq_of_functor_eq {m m' : Assignment p R}
    (h : evalFunctor m.coefficientModel = evalFunctor m'.coefficientModel)
    (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    Exact.gate m.data n g as qs = Exact.gate m'.data n g as qs := by
  rw [← gate_eval m, ← gate_eval m', evaluate_eq_of_functor_eq h]

theorem circuit_eq_of_functor_eq {m m' : Assignment p R}
    (h : evalFunctor m.coefficientModel = evalFunctor m'.coefficientModel) :
    circuit m.data p.qubits.length p.code = circuit m'.data p.qubits.length p.code := by
  rw [← circuit_eval m, ← circuit_eval m', evaluate_eq_of_functor_eq h]

theorem read_unitary {s : String} (h : read s = .ok p) :
    circuit (scalars p) p.qubits.length p.code ∈ unitaryGroup _ (Closed p) := by
  obtain ⟨_,_,valid⟩ := frontend_sound h
  exact circuit_unitary _ _ _ (fun c hc f hf => supports (valid.2 c hc f hf))

end Closed
end LLVQM.IR
