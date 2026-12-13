import LLVQM.IR.Backend
import LLVQM.IR.DynamicSemantics
import LLVQM.IR.Period
import LLVQM.IR.PassProofs
import LLVQM.IR.RuleProofs
import LLVQM.IR.Examples.Bell
import LLVQM.IR.Examples.Conjugation
import LLVQM.IR.Examples.Presentations
import LLVQM.IR.Examples.Rotations
import Lean.Util.CollectAxioms

/-! LLVQM IR 1. Import LLVQM.IR alone for the executable front end.
    This entry point also checks the transitive dependencies of the proofs. -/
namespace LLVQM.IR

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Term.eval_subst, ``derivation_sound, ``of_inverse, ``had_sq,
      ``lex_sound, ``parse_sound, ``piece_sound, ``angle_sound, ``angle_eval_sound, ``address_sound, ``readTerm_sound,
      ``Program.declared_sound, ``infer_sound, ``check_sound, ``frontend_sound,
      ``Module.valid, ``Module.parse_sound, ``Module.read_render, ``Module.parse_render,
      ``Module.unitary, ``Module.lower_toQIR, ``dyadic_eq_angle, ``Program.Standard.data,
      ``Dynamic.Module.read_render, ``Dynamic.unitary_matrix, ``Dynamic.execute_normalized,
      ``Dynamic.qir_paths,
      ``Module.realizable_of_lower, ``Call.ofMachine_matrix, ``gate_reducePi, ``Bell.lower,
      ``Module.evaluate_matrix, ``Module.evaluate_readout, ``Module.readout_sum,
      ``Pass.interface, ``Pass.preservesAssumptions, ``Pass.preservesCircuit, ``Pass.preservesReadout,
      ``Rule.cancelX_sound, ``Rule.certifiedCancelX, ``Rule.certifiedMergeRz,
      ``Rule.rewriteRz_preservesCircuit, ``Rule.rewriteRz_preservesReadout,
      ``Context.emptyTerminal, ``Context.binaryLimit, ``eval_preservesFiniteProducts,
      ``HArrow_sq, ``HArrow_eval, ``Assignment.coefficient_preserves,
      ``Closed.supports, ``Closed.eval_spin, ``Closed.gate_entry, ``Closed.gate_eval,
      ``Closed.circuit_eval, ``Closed.evaluate_eq_of_functor_eq, ``Closed.gate_eq_of_functor_eq,
      ``Closed.circuit_eq_of_functor_eq, ``Closed.read_unitary, ``Conjugation.parsed,
      ``Conjugation.differentModels, ``Conjugation.differentFunctors, ``Conjugation.differentGate,
      ``Coeff.stage_map_comp, ``Coeff.exists_common_stage, ``Coeff.colimit,
      ``Coeff.cyclotomic_model, ``Coeff.hadamard_coeff, ``Coeff.hadamard_mem_sixteenth,
      ``Phase.split, ``normalize_eval, ``standard_cyclotomic, ``formal_supports,
      ``pi_quarter, ``thirds, ``specialize_monomial, ``Exact.rz_thirds, ``Exact.controlled_phase,
      ``Exact.unitary, ``Exact.gate_eval_complex, ``Exact.gate_eval_symbolic,
      ``specialize_star, ``Exact.specialize_circuit, ``Exact.specialize_readout,
      ``Rotations.checked, ``Rotations.realizable, ``Rotations.compose, ``Rotations.quarter_phase,
      ``Rotations.one_radian, ``Exact.rz_two_pi, ``Exact.rz_four_pi, ``Exact.phase_two_pi,
      ``certify, ``read_certified, ``Certified.unitary, ``base_realizable,
      ``Examples.inconsistent_checked, ``Examples.inconsistent_no_model, ``Examples.reversed_certified,
      ``read_unitary, ``readout_normalized, ``probability_sum, ``tensor_independent, ``complex_independent,
      ``Bell.bell_checked, ``Bell.accepted, ``Bell.realizable, ``Bell.functor_column,
      ``Bell.bell_weights, ``Bell.bell_probability, ``Bell.complex_column, ``Bell.agrees,
      ``Bell.modSeven_weights, ``Bell.modSeven_normalized, ``Bell.no_probability] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"

end LLVQM.IR
