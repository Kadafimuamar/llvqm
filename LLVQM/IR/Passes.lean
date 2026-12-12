import LLVQM.IR

namespace LLVQM.IR

/-- Options accepted by the standard pass pipeline. -/
inductive Pass where
  | cancelX
  deriving BEq, Repr

def Pass.all : List Pass := [.cancelX]

def Pass.name : Pass → String
  | .cancelX => "cancel-x"

def Pass.parsePipeline (spec : String) : Except String (List Pass) :=
  (spec.splitOn ",").mapM fun field => do
    let name := field.trimAscii.toString
    let some pass := Pass.all.find? (·.name == name) | throw s!"unknown pass '{name}'"
    return pass

/-- Add a gate to an optimized suffix, cancelling adjacent identical X gates. -/
def cancelXStep (call : Call) (suffix : List Call) : List Call :=
  match call, suffix with
  | ⟨.x, [], [q]⟩, ⟨.x, [], [r]⟩ :: rest =>
    if q = r then rest else call :: suffix
  | _, _ => call :: suffix

/-- A right fold also cancels pairs exposed by earlier cancellations. -/
def cancelAdjacentX (code : List Call) : List Call := code.foldr cancelXStep []

def Pass.run (pass : Pass) (p : Program) : Program :=
  match pass with
  | .cancelX => { p with code := cancelAdjacentX p.code }

end LLVQM.IR
