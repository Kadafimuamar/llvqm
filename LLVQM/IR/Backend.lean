import LLVQM.IR.Lawvere

/-! Proofs at the boundary of the exact IR and the numerical machine. -/
noncomputable section
namespace LLVQM.IR
open Matrix LLVQM.Quantum

/-- Imported binary64 radians have precisely the machine's real meaning. -/
theorem dyadic_eq_angle (x : Float) : (dyadic x : ℝ) = Quantum.angle x := by
  unfold dyadic Quantum.angle
  cases x.toModel.unpack <;> simp
  split <;> simp

/-- Importing a gate preserves its full addressed complex matrix. -/
theorem Call.ofMachine_matrix (n : ℕ) (g : Gate) (args : List Float) (qs : List ℕ)
    (θ : String → ℝ) :
    Exact.denote (standard θ) n (Call.ofMachine g args qs) =
      (Quantum.gate n g (args.map Quantum.angle) qs).val := by
  rw [Exact.call_eval_complex]
  simp [Call.ofMachine, List.map_map, Function.comp_def, normalize_eval, values, dyadic_eq_angle]

/-- The default backend has a concrete standard model for every theory
    it accepts. The two tests on the H coefficient correspond to its laws. -/
def Program.Standard.assignment {p : Program} (h : p.Standard) (θ : String → ℝ) :
    Assignment p ℂ where
  symbols := fun _ _ _ => (standard θ).h
  phase := (standard θ).phase
  half := (standard θ).half
  laws := by
    intro n t u law ρ
    have H : HadamardLaw (standard θ).h := standard_supports θ .hadamard
    obtain ⟨e,he,hn,ht,hu⟩ := law
    rcases h.2 e he with rfl | rfl <;> subst n
    · change some (adj (.const "h" : Term 0)) = some t at ht
      change some (.const "h" : Term 0) = some u at hu
      cases ht; cases hu
      exact H.fixed
    · change some ((1+1 : Term 0) * .const "h" * .const "h") = some t at ht
      change some (1 : Term 0) = some u at hu
      cases ht; cases hu
      change (1+1)*(standard θ).h*(standard θ).h = 1
      simpa only [one_add_one_eq_two] using H.norm
  features := by
    intro f _
    unfold Program.coeffH
    rw [h.1]
    exact standard_supports θ f

theorem Program.Standard.data {p : Program} (h : p.Standard) (θ : String → ℝ) :
    (h.assignment θ).data = standard θ := by
  unfold Assignment.data Program.coeffH
  rw [h.1]
  rfl

theorem Module.realizable_of_lower {m : Module} {b : Bindings} {p : LLVQM.Program}
    (ok : m.lower b = .ok p) : m.program.Realizable := by
  by_cases h : m.program.Standard
  · exact ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨h.assignment (fun _ => 0)⟩⟩
  · simp [Module.lower, h, throw, bind, Except.bind] at ok

namespace Module
variable (m : Module) {R : Type} [CommRing R] [StarRing R]

/-- The module's exact circuit matrix over its own coefficient theory. -/
def matrix := circuit (Closed.scalars m.program) m.program.qubits.length m.program.code

theorem unitary : m.matrix ∈ unitaryGroup _ (Closed m.program) :=
  Closed.read_unitary m.checked

theorem evaluate_matrix (a : Assignment m.program R) :
    (Closed.evaluate a).mapMatrix m.matrix = circuit a.data m.program.qubits.length m.program.code :=
  Closed.circuit_eval a _ _

/-- The output weight can also be constructed before choosing a model. -/
def readout (out : List Bool) : W (Closed m.program) :=
  readoutWeight (Closed.scalars m.program) m.program out

theorem evaluate_readout (a : Assignment m.program R) (out : List Bool) :
    Closed.evaluate a (m.readout out).val = (readoutWeight a.data m.program out).val :=
  Exact.map_readout _ _ _ _ _ (Closed.eval_adjoint a) (m.evaluate_matrix a)

theorem readout_sum : ∑ o ∈ outcomes m.program, m.readout o = 1 := by
  apply Subtype.ext
  apply Closed.evaluate_ext
  intro S _ _ a
  change Closed.evaluate a ((W (Closed m.program)).subtype (∑ o ∈ outcomes m.program, m.readout o)) =
    Closed.evaluate a ((W (Closed m.program)).subtype 1)
  rw [map_sum, map_sum, map_one, map_one]
  have h := congrArg (W S).subtype (readout_normalized m.checked a)
  rw [map_sum, map_one] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  exact m.evaluate_readout a i

end Module
end LLVQM.IR
