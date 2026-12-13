import QJITExample.Interface

namespace QJITExample
open LLVQM.QJIT

def prepare : Family signature :=
  ⟨fun _ _ args => [⟨if args.select args.value then .h else .x, [], [0]⟩]⟩

end QJITExample
