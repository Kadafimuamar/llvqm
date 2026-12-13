import QuantumGenerics.WidthIR

namespace QuantumGenerics

def prepare : Family := fun n =>
  .ofCode n (if n = 0 then [] else [⟨.h, [], [0]⟩])

end QuantumGenerics
