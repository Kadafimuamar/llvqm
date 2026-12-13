import LLVQM.QJIT

namespace QJITExample

open LLVQM.QJIT

structure Inputs (T : Type) (n : Nat) where
  value : T
  select : T → Bool
  target : Fin n

structure Observation (T : Type) (n : Nat) where
  value : T
  target : Fin n
  bits : Vector Bool 3

def signature : Signature where
  Args := Inputs
  Result := fun T n _ => Observation T n
  frame := fun _ n args =>
    let base := Frame.positional n [args.target, ⟨0, Nat.zero_lt_of_lt args.target.isLt⟩]
    { base with layout := { base.layout with readout := some [⟨"out", some 3, [1, 0, 1]⟩] } }
  decode := fun _ _ args bits => do
    let arr := bits.toArray
    if h : arr.size = 3 then return ⟨args.value, args.target, ⟨arr, h⟩⟩
    else throw "expected three ordered public bits"

end QJITExample
