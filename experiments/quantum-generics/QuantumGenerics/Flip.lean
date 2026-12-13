import QuantumGenerics.WidthIR

namespace QuantumGenerics

def flipLast : Family := fun n =>
  .ofCode n (if n = 0 then [] else [⟨.x, [], [n - 1]⟩])

end QuantumGenerics
