import LLVQM.IR.PassCore
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace LLVQM.IR

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Module.parse_sound, ``Pass.preservesEvaluation, ``Pass.preservesAmplitudes,
      ``Pass.interface, ``Pass.preservesAssumptions] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"

end LLVQM.IR
