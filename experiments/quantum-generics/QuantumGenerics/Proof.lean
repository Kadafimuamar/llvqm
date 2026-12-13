import QuantumGenerics.Entry
import LLVQM.IR.Semantics

namespace QuantumGenerics

open LLVQM.IR

variable {R : Type} [CommRing R] [StarRing R]

private theorem circuit_append (d : Scalars R) (n : Nat) (a b : List Call) :
    circuit d n (a ++ b) = circuit d n b * circuit d n a := by
  induction a with
  | nil => simp [circuit]
  | cons c cs ih => simp only [List.cons_append, circuit, ih, mul_assoc]

/-- The same exact operator as independently applying the right circuit after the left. -/
theorem link_operator (d : Scalars R) (n : Nat) (a b : Family) :
    circuit d n ((link a b n).val.code) =
      circuit d n (b n).val.code * circuit d n (a n).val.code :=
  circuit_append d n _ _

theorem link_assoc (a b c : Family) : link (link a b) c = link a (link b c) := by
  funext n
  apply Subtype.ext
  change unitaryProgram n (((a n).val.code ++ (b n).val.code) ++ (c n).val.code) = _
  rw [List.append_assoc]
  rfl

/-- Every checker-admitted instance has the composed operator, including phase. -/
theorem entry_operator (d : Scalars R) (n : Nat)
    (m : { m : Module // m.program = closedProgram (entry n) (readout n) }) :
    circuit d n m.val.program.code =
      circuit d n (flipLast n).val.code *
        (circuit d n (entangle n).val.code * circuit d n (prepare n).val.code) := by
  rw [m.property]
  change circuit d n (entry n).val.code = _
  rw [entry, link_operator, linked, link_operator]

example (_a : Fragment n) (_b : Fragment (n + 1)) : True := by
  fail_if_success have _ := _a.thenDo _b
  trivial

#print axioms link_operator
#print axioms link_assoc
#print axioms entry_operator
#print axioms closedProgram_width

end QuantumGenerics
