import QuantumGenerics.WidthIR

namespace QuantumGenerics

def entangle : Family := fun n =>
  .ofCode n ((List.finRange n).tail.map (fun q => ⟨.cx, [], [0, q.val]⟩))

end QuantumGenerics
