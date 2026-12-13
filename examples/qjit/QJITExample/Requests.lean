import QJITExample.Entry

namespace QJITExample
open LLVQM.QJIT

inductive Color where
  | red | blue
  deriving DecidableEq, Repr

inductive Switch where
  | on | off
  deriving DecidableEq, Repr

inductive Key where
  | color | switch | colorFunction (n : Nat) | higher | erased
  deriving BEq, DecidableEq, Repr

abbrev scope : Scope where
  Key := Key
  denote
    | .color => Color
    | .switch => Switch
    | .colorFunction n => Fin n → Color
    | .higher => (Color → Color) → Color
    | .erased => PLift True

abbrev Job := Request scope signature

/-- Resolve a type application after the open link has been compiled. The
same input width determines both the payload type and the typed wire. -/
def request (name : String) (n : Nat) : Except String Job := do
  if h : 2 ≤ n ∧ n ≤ 8 then
    let target : Fin n := ⟨n - 1, by omega⟩
    match name with
    | "color" =>
      let inputs : Inputs Color n := ⟨.red, (· == .red), target⟩
      return ⟨.color, n, inputs⟩
    | "switch" =>
      let inputs : Inputs Switch n := ⟨.off, (· == .on), target⟩
      return ⟨.switch, n, inputs⟩
    | "composite" =>
      let inputs : Inputs (Fin n → Color) n :=
        ⟨fun i => if i == target then .red else .blue, fun f => f target == .red, target⟩
      return ⟨.colorFunction n, n, inputs⟩
    | "higher" =>
      let inputs : Inputs ((Color → Color) → Color) n :=
        ⟨fun f => f .red, fun f => f id == .red, target⟩
      return ⟨.higher, n, inputs⟩
    | "erased" =>
      let inputs : Inputs (PLift True) n := ⟨⟨True.intro⟩, fun _ => true, target⟩
      return ⟨.erased, n, inputs⟩
    | _ => throw "unknown type witness; expected color, switch, composite, higher or erased"
  else throw "the qJIT example expects a width from 2 through 8"

end QJITExample
