import LLVQM.IR.Certification
import LLVQM.IR.Symbolic

/-! Two boundary cases for the distinction between elaboration, certification
    and nontrivial realizability. -/
noncomputable section
namespace LLVQM.IR.Examples

abbrev inconsistent : Program where
  theory := some "Empty"
  laws := [⟨0,["0"],["1"]⟩]

theorem inconsistent_checked :
    read "llq 1\ntheory Empty\naxiom 0 0 = 1" = .ok inconsistent := by cbv

theorem inconsistent_no_model : ¬inconsistent.Realizable :=
  contradiction_unrealizable (by decide)

/-- Both equations are backwards compared with the finite H checker. -/
abbrev reversed : Program where
  theory := some "Reverse"
  laws := [⟨0,["1"],["2","h","*","h","*"]⟩, ⟨0,["h"],["h","star"]⟩]
  qubits := ["a"]
  code := [⟨.h,[],[0]⟩]

def reversedSource :=
  "llq 1\ntheory Reverse\naxiom 0 h = h star\naxiom 0 1 = 2 h * h *\nqubit a\ngate h a"

set_option cbv.maxSteps 500000 in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8000 in
theorem reversed_pending : pending reversedSource = .ok reversed := by cbv

theorem reversed_certified : Certified reversedSource reversed := by
  apply certify reversed_pending
  intro R _ _ m c hc f hf
  have e : c = ⟨.h,[],[0]⟩ := List.mem_singleton.mp hc
  subst c
  have e : f = .hadamard := List.mem_singleton.mp hf
  subst f
  exact hadamard_of_derivations (.symm (.given (by decide))) (.symm (.given (by decide))) m

end LLVQM.IR.Examples
