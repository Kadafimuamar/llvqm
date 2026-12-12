import LLVQM.Lowering
import LLVQM.StateVector
import LLVQM.OpenQASM.Text
import LLVQM.QIR.Printer
import LLVQM.QIR.Reader
import LLVQM.Qiskit

/-! LLVQM IR, its machine lowering and the external format adapters. -/
namespace LLVQM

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

def OpenQASM.readIR (source : String) : Except String IR.Module :=
  OpenQASM.parse source >>= OpenQASM.Program.toIR

def QIR.readIR (source : String) (mode : QIR.ReadMode := .strict) : Except String IR.Module :=
  QIR.parse source mode >>= QIR.Module.toIR

def irToQIR (source : String) (bindings : IR.Bindings := []) : Except String String := do
  return (← (← fromIR source).toQIR bindings).render

def irToOpenQASM (source : String) (bindings : IR.Bindings := []) : Except String String := do
  return (← (← fromIR source).toOpenQASM bindings).render

def openQASMToIR (source : String) : Except String String := toIR <$> OpenQASM.readIR source

def qirToIR (source : String) (mode : QIR.ReadMode := .strict) : Except String String :=
  toIR <$> QIR.readIR source mode

end LLVQM
