import QuantumGenerics.Linked
import QuantumGenerics.Flip

namespace QuantumGenerics

def entry : Family := link linked flipLast

def readout (n : Nat) : List (Fin n) := (List.finRange n).reverse

end QuantumGenerics
