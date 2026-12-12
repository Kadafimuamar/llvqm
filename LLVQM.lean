import LLVQM.Lowering
import LLVQM.StateVector
import LLVQM.OpenQASM.Text
import LLVQM.QIR.Printer
import LLVQM.QIR.Reader

/-! LLVQM IR, its machine lowering and the external format adapters. -/
namespace LLVQM

/-- Compile a structured OpenQASM program to a QIR module. -/
def OpenQASM.Program.toQIR (source : OpenQASM.Program) : Except String QIR.Module :=
  QIR.encode <$> source.lower

/-- Validate the generated program against the budget of the receiving reader.
    A QIR input can itself be larger than the OpenQASM expansion budget. -/
def Program.toOpenQASMWithLimit (source : Program) (limit : Nat) :
    Except String OpenQASM.Program := do
  let encoded := OpenQASM.encodeForLimit source limit
  discard (encoded.lowerWithLimit limit)
  return encoded

def IR.Module.toOpenQASM (m : IR.Module) (bindings : IR.Bindings := []) :
    Except String OpenQASM.Program := do
  (← m.lower bindings).toOpenQASMWithLimit OpenQASM.defaultExpansionLimit

def IR.Module.toQIR (m : IR.Module) (bindings : IR.Bindings := []) : Except String QIR.Module :=
  QIR.encode <$> m.lower bindings

theorem IR.Module.lower_toQIR (m : IR.Module) (bindings : IR.Bindings) :
    (m.toQIR bindings >>= QIR.Module.lower) = m.lower bindings := by
  unfold IR.Module.toQIR
  cases m.lower bindings with
  | error => rfl
  | ok p => exact QIR.lower_encode p

def QIR.Module.toIR (source : QIR.Module) : Except String IR.Module := do
  (← source.lower).toIR

def OpenQASM.Program.toIR (source : OpenQASM.Program) : Except String IR.Module := do
  (← source.lower).toIR

def QIR.Module.toOpenQASMWithLimit (source : QIR.Module) (limit : Nat) :
    Except String OpenQASM.Program := do
  (← source.lower).toOpenQASMWithLimit limit

def QIR.Module.toOpenQASM (source : QIR.Module) : Except String OpenQASM.Program :=
  source.toOpenQASMWithLimit OpenQASM.defaultExpansionLimit

/-- A successfully compiled module has precisely the machine program
specified by the OpenQASM lowering, independent of the backend. -/
theorem OpenQASM.Program.lower_toQIR (source : OpenQASM.Program) :
    (source.toQIR >>= QIR.Module.lower) = source.lower := by
  unfold toQIR
  cases source.lower with
  | error _ => rfl
  | ok p => exact QIR.lower_encode p

def fromOpenQASM (source : String) : Except String Program :=
  OpenQASM.parse source >>= OpenQASM.Program.lower

def fromQIR (source : String) (mode : QIR.ReadMode := .strict) : Except String Program :=
  QIR.parse source mode >>= QIR.Module.lower

def toOpenQASM (p : Program) : String := (OpenQASM.encode p).render

def toQIR (p : Program) : String := (QIR.encode p).render

def irToQIR (source : String) (bindings : IR.Bindings := []) : Except String String := do
  return (← (← fromIR source).toQIR bindings).render

def irToOpenQASM (source : String) (bindings : IR.Bindings := []) : Except String String := do
  return (← (← fromIR source).toOpenQASM bindings).render

def openQASMToIR (source : String) : Except String String := do
  return toIR (← (← OpenQASM.parse source).toIR)

def qirToIR (source : String) (mode : QIR.ReadMode := .strict) : Except String String := do
  return toIR (← (← QIR.parse source mode).toIR)

def openQASMToQIR (source : String) : Except String String := do
  return (← (← OpenQASM.parse source).toQIR).render

def qirToOpenQASM (source : String) (mode : QIR.ReadMode := .strict) : Except String String := do
  let src ← QIR.parse source mode
  return (← src.toOpenQASM).render

end LLVQM
