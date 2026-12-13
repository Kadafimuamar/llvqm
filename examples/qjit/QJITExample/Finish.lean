import QJITExample.Interface

namespace QJITExample
open LLVQM.QJIT

def finish : Family signature :=
  ⟨fun _ _ args => [⟨.x, [], [args.target.val]⟩]⟩

end QJITExample
