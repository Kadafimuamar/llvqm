import QJITExample.Interface

namespace QJITExample
open LLVQM.QJIT

def entangle : Family signature :=
  ⟨fun _ n _ => (List.range' 1 (n - 1)).map (fun q => ⟨.cx, [], [0, q]⟩)⟩

end QJITExample
