import LLVQM.LLQ.Checker
import LLVQM.IR.Verified

/-! Compatibility for the original LLQ entry point. Keep the legacy names
    as aliases of the same definitions, proofs and coefficient models. -/
namespace LLVQM.LLQ

export LLVQM.IR (congruence QTerm cls plug proj plug_proj plug_id plug_plug Context
  qEval eval_plug evalFunctor eval_preservesFiniteProducts Symbols phaseIndex coefficientInterp
  eval_spin ringInterp closed HadamardLaw of_inverse ringTheory ringModel hValue hTheory
  hModel had had_sq eval_const hTerms eval_hTerms two HArrow HArrow_sq HArrow_eval
  Weight W weight Probability Independent tensor_independent complex_nonneg complexProbability
  complex_independent Exponents Affine GroupRing piAngle part normalize values angleValue
  piAngle_eval normalize_eval AngleMeaning angle_eval_sound halfExp halfExp_zero halfExp_add
  halfExp_neg Phase standardPhase standard_zeta standard_cyclotomic piUnit monomial monomial_add
  character scalarIncl specialize specialize_monomial thirds Scalars standard standard_supports
  trivialPhase Assignment Discharged circuit circuit_unitary read_unitary amplitude observe
  readoutWeight weights_normalized outcomes readout_normalized probability_sum pending
  pending_sound Certified certify read_certified hadamard_of_derivations Closed constant
  dagger dagger_single dagger_involutive star_constant specialize_constant specialize_star
  monomial_neg formalPhase incl_pi pi_quarter formal_cyclotomic hCoeff halfCoeff formal
  formal_supports baseAssignment base_realizable contradiction_unrealizable)

attribute [scoped instance] LLVQM.IR.instStarRingGroupRing

namespace Term
export LLVQM.IR.Term (spin half)
end Term
namespace Context
export LLVQM.IR.Context (mk size emptyTerminal left right binaryLimit Index offset
  product bundle productLimit mappedLimit)
end Context
namespace HadamardLaw
export LLVQM.IR.HadamardLaw (mk fixed norm)
end HadamardLaw
namespace Weight
export LLVQM.IR.Weight (zero sq add mul)
end Weight
namespace Probability
export LLVQM.IR.Probability (mk p one normalized)
end Probability
namespace Independent
export LLVQM.IR.Independent (mk mul)
end Independent
namespace Coeff
export LLVQM.IR.Coeff (Index zeta stage primitive cyclotomic_model zeta_mem half_mem root_mem
  star_mem_stage zeta_map stage_le stage_map_comp common directed union mem_union A
  exists_common_stage inc colimit eighth sixteenth hadamard_coeff hadamard_mem hadamard_mem_sixteenth)
end Coeff
namespace AngleMeaning
export LLVQM.IR.AngleMeaning (nil cons)
end AngleMeaning
namespace ParsesAngle
export LLVQM.IR.ParsesAngle (meaning)
end ParsesAngle
namespace Phase
export LLVQM.IR.Phase (mk u zero add neg norm nsmul split Cyclotomic)
end Phase
namespace Scalars
export LLVQM.IR.Scalars (mk phase h half supports)
end Scalars
namespace Program
export LLVQM.IR.Program (Realizable coefficientTheory includes_declared)
end Program
namespace Assignment
export LLVQM.IR.Assignment (mk symbols phase half laws features interp data model preserves
  support coefficientModel coefficient_preserves)
end Assignment
namespace Valid
export LLVQM.IR.Valid (discharged)
end Valid
namespace Certified
export LLVQM.IR.Certified (mk source obligations unitary)
end Certified
namespace Closed
export LLVQM.IR.Closed (mk term ofTerm arrow value value_of out_value ext value_add value_mul
  value_neg value_star evaluate evaluate_ext spin eval_spin eval_adjoint phase scalars eval_h
  eval_half eval_phase supports gate_eval circuit_eval gate_entry evaluate_eq_of_functor_eq
  gate_eq_of_functor_eq circuit_eq_of_functor_eq read_unitary)
end Closed
namespace Exact
export LLVQM.IR.Exact (Mat twoByTwo x z h spin phases turn rz rx global cosine sine ry u
  unit_two unit_x unit_z unit_h unit_phases i_sq unit_ry wire unit_wire swap gate denote unitary
  spin_spec spin_double turn_spec rz_spec global_spec h_spec x_spec z_spec spin_i cos_spec sin_spec
  ry_spec rx_spec u_spec wire_spec swap_spec gate_eval_complex call_eval_complex rz_two_pi
  rz_four_pi phase_two_pi map_phases map_two map_wire map_gate map_circuit map_spin map_h map_half
  specialize_gate gate_eval_symbolic specialize_circuit rz_add rz_thirds controlled_phase specialize_readout)
end Exact
namespace Bell
export LLVQM.IR.Bell (program source bell_checked accepted assignment h_law column bell_weights
  bell_probability complexModel realizable complex_column agrees modSeven modSeven_weights
  modSeven_normalized no_probability h_value functor_column)
end Bell
namespace Rotations
export LLVQM.IR.Rotations (program source first second quarter checked realizable compose
  quarter_phase one_radian)
end Rotations
namespace Conjugation
export LLVQM.IR.Conjugation (p parsed std altPhase alt altOK ordinary conjugated entryDiffers
  differentGate differentFunctors differentModels)
end Conjugation
namespace Examples
export LLVQM.IR.Examples (inconsistent inconsistent_checked inconsistent_no_model reversed
  reversedSource reversed_pending reversed_certified)
end Examples

end LLVQM.LLQ
