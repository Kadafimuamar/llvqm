import LLVQM.StateVector
import LLVQM.OpenQASM.Text
import LLVQM.QIR.Printer
import LLVQM.QIR.Reader

/-! Bidirectional transpilation through validated LLVQM programs. -/
namespace LLVQM

/-- Compile a structured OpenQASM program to a QIR module. -/
def OpenQASM.Program.toQIR (source : OpenQASM.Program) : Except String QIR.Module :=
  QIR.encode <$> source.lower

/-- Recover canonical OpenQASM from a structured QIR entry point. -/
def QIR.Module.toOpenQASM (source : QIR.Module) : Except String OpenQASM.Program :=
  OpenQASM.encode <$> source.lower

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

def openQASMToQIR (source : String) : Except String String := do
  return (← (← OpenQASM.parse source).toQIR).render

def qirToOpenQASM (source : String) (mode : QIR.ReadMode := .strict) : Except String String :=
  toOpenQASM <$> fromQIR source mode

end LLVQM
