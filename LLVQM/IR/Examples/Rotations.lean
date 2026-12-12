import LLVQM.IR.Symbolic

noncomputable section
namespace LLVQM.IR.Rotations

def source := include_str "../../../examples/rotations.llq"

abbrev first : Angle := [⟨1/3, "theta"⟩]
abbrev second : Angle := [⟨2/3, "theta"⟩]
abbrev quarter : Angle := [⟨1/4, "pi"⟩]

abbrev program : Program where
  params := ["theta"]
  qubits := ["q"]
  code := [⟨.rz,[first],[0]⟩, ⟨.rz,[second],[0]⟩, ⟨.rz,[quarter],[0]⟩]
  outputs := [0]

set_option cbv.maxSteps 500000 in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
theorem checked : read source = .ok program := by cbv

theorem realizable : program.Realizable := base_realizable rfl rfl

theorem compose :
    Exact.rz formal (normalize second) * Exact.rz formal (normalize first) =
      Exact.rz formal (normalize [⟨1,"theta"⟩]) := by
  rw [Exact.rz_add]
  congr 1
  simp [normalize, first, second, part, ← Finsupp.single_add]
  norm_num

theorem quarter_phase :
    monomial (normalize quarter) = constant ⟨Coeff.zeta Coeff.sixteenth,
      Coeff.mem_union.mpr ⟨_, Coeff.zeta_mem Coeff.sixteenth⟩⟩ := by
  simpa [normalize, quarter, part] using pi_quarter

theorem one_radian (θ : String → ℝ) :
    specialize θ (monomial (normalize [⟨1,""⟩])) = halfExp 1 := by
  rw [specialize_monomial]
  simp [standardPhase, normalize_eval, values]

end LLVQM.IR.Rotations
