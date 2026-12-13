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

def OpenQASM.readIR := OpenQASM.readExactIR

def QIR.readIR (source : String) (mode : QIR.ReadMode := .strict) : Except String IR.Module :=
  QIR.parse source mode >>= QIR.Module.toIR

def QIR.readCheckedIR (source : String) (mode : QIR.ReadMode := .strict) :
    Except String IR.Dynamic.CheckedInput := do
  let module ← QIR.parse source mode
  let p ← module.lower
  match p.toIR with
  | .ok m => return .static m
  | .error message =>
    let c := p.circuit
    let slots := c.code.filterMap fun
      | .measure _ r => some r
      | _ => none
    unless IR.Dynamic.needsOrdered c || !QIR.isBase module.body ||
        (Std.TreeSet.ofList slots).size != slots.length do throw message
    let registers := if c.outputs.isEmpty then [] else [("out", some c.outputs.length)]
    IR.Dynamic.CheckedInput.ofOrdered (← IR.Dynamic.fromMachine p registers)

def readCheckedLLQ (source : String) : Except String IR.Dynamic.CheckedInput := do
  if IR.Dynamic.isSource source then
    return ← IR.Dynamic.CheckedInput.ofOrdered
      (← (IR.Dynamic.Module.parse source).mapError IR.Dynamic.Diagnostic.text)
  return .static (← fromIR source)

def IR.Dynamic.Module.toQIR (m : IR.Dynamic.Module) (bindings : IR.Bindings := []) :
    Except String QIR.Module := QIR.encode <$> m.lower bindings

theorem IR.Dynamic.Module.lower_toQIR (m : IR.Dynamic.Module) (bindings : IR.Bindings) :
    (m.toQIR bindings >>= QIR.Module.lower) = m.lower bindings := by
  unfold IR.Dynamic.Module.toQIR
  cases m.lower bindings with
  | error => rfl
  | ok p => exact QIR.lower_encode p

def irToQIR (source : String) (bindings : IR.Bindings := []) : Except String String := do
  match ← readCheckedLLQ source with
  | .static m => return (← m.toQIR bindings).render
  | .dynamic m => return (← m.toQIR bindings).render

def irToOpenQASM (source : String) (bindings : IR.Bindings := []) : Except String String := do
  match ← readCheckedLLQ source with
  | .static m => return (← m.toOpenQASM bindings).render
  | .dynamic m => return (← m.toOpenQASM bindings).render

def openQASMToIR (source : String) : Except String String :=
  IR.Dynamic.CheckedInput.render <$> OpenQASM.readCheckedIR source

def qirToIR (source : String) (mode : QIR.ReadMode := .strict) : Except String String :=
  IR.Dynamic.CheckedInput.render <$> QIR.readCheckedIR source mode

end LLVQM
