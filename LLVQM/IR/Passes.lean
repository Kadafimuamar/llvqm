import LLVQM.IR

namespace LLVQM.IR

/-- Options accepted by the standard pass pipeline. -/
inductive Pass where
  | cancelX
  | cancelCX
  | cancelCCX
  deriving BEq, Repr

def Pass.all : List Pass := [.cancelX, .cancelCX, .cancelCCX]

def Pass.name : Pass → String
  | .cancelX => "cancel-x"
  | .cancelCX => "cancel-cx"
  | .cancelCCX => "cancel-ccx"

def Pass.parsePipeline (spec : String) : Except String (List Pass) :=
  (spec.splitOn ",").mapM fun field => do
    let name := field.trimAscii.toString
    let some pass := Pass.all.find? (·.name == name) | throw s!"unknown pass '{name}'"
    return pass

def Pass.cancelGate : Pass → Gate
  | .cancelX => .x
  | .cancelCX => .cx
  | .cancelCCX => .ccx

def Pass.matches (pass : Pass) (call : Call) : Prop :=
  call.gate = pass.cancelGate ∧ call.args = [] ∧ call.wires.length = pass.cancelGate.arity

instance (p : Pass) (call : Call) : Decidable (p.matches call) := by
  unfold Pass.matches
  infer_instance

/-- Add a gate to an optimized suffix, cancelling an identical adjacent pair.
    Wire order is significant, including the direction of CX. -/
def Pass.cancelStep (pass : Pass) (call : Call) (suffix : List Call) : List Call :=
  match suffix with
  | next :: rest => if pass.matches call ∧ call = next then rest else call :: suffix
  | [] => [call]

/-- A right fold also cancels pairs exposed by earlier cancellations. -/
def Pass.cancelAdjacent (pass : Pass) (code : List Call) : List Call :=
  code.foldr pass.cancelStep []

def cancelXStep : Call → List Call → List Call := Pass.cancelStep .cancelX

def cancelAdjacentX : List Call → List Call := Pass.cancelAdjacent .cancelX

def Pass.run (pass : Pass) (p : Program) : Program :=
  { p with code := pass.cancelAdjacent p.code }

end LLVQM.IR
