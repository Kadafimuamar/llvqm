import LLVQM.Lowering
import Lean.Data.Json

/-! QPY uses the Qiskit SDK for serialization. The bridge exchanges flat
    circuit data with Lean, which checks and lowers the LLQ module. -/
namespace LLVQM.Qiskit

open Lean

private structure GateData where
  name : String
  angles : List UInt64
  wires : List Nat
  deriving FromJson, ToJson

private structure CircuitData where
  qubits : Nat
  gates : List GateData
  outputs : List Nat
  deriving FromJson, ToJson

private def GateData.operation (call : GateData) : Except String Instruction := do
  let some gate := Gate.all.find? (·.name == call.name) |
    throw s!"unsupported Qiskit gate '{call.name}'"
  return .op (.gate gate (call.angles.map Float.ofBits) call.wires)

private def CircuitData.toIR (data : CircuitData) : Except String IR.Module := do
  let gates ← data.gates.mapM GateData.operation
  let mut slots : Std.TreeMap Nat Nat := {}
  let mut measurements := #[]
  let mut outputs := #[]
  -- The bridge supplies wires in flat classical-bit order. Repeated terminal
  -- Z measurements of an unchanged wire share one physical result.
  for wire in data.outputs do
    if let some slot := slots[wire]? then
      outputs := outputs.push slot
    else
      let slot := measurements.size
      slots := slots.insert wire slot
      measurements := measurements.push (Instruction.measure wire slot)
      outputs := outputs.push slot
  let code := gates ++ measurements.toList
  (← Circuit.validate ⟨data.qubits, measurements.size, code, outputs.toList⟩).toIR

private def CircuitData.ofIR (m : IR.Module) (bindings : IR.Bindings) :
    Except String CircuitData := do
  let c := (← m.lower bindings).circuit
  unless c.outputs.length == c.results && (Std.TreeSet.ofList c.outputs).size == c.results do
    throw "Qiskit export requires one public bit for each terminal measurement"
  let mut gates := #[]
  for inst in c.code do
    match inst with
    | .op (.gate g args qs) => gates := gates.push ⟨g.name, args.map Float.toBits, qs⟩
    | .measure .. => pure ()
    | _ => throw "unexpected instruction in LLQ lowering"
  return ⟨c.qubits, gates.toList, m.program.publicWires⟩

private def bridge (mode : String) (input : ByteArray) : IO ByteArray := do
  let python := (← IO.getEnv "LLVQM_PYTHON").getD "python3"
  let (child, out, err, failure) ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := python, args := #["-I", "-c", include_str "Qiskit/bridge.py", mode]
      stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
    let out ← IO.asTask (IO.FS.Stream.ofHandle child.stdout).readBinToEnd .dedicated
    let err ← IO.asTask child.stderr.readToEnd .dedicated
    let failure ← try
        stdin.write input
        stdin.flush
        pure none
      catch e => pure (some e)
    pure (child, out, err, failure)
  let code ← child.wait
  let diagnostic ← IO.ofExcept err.get
  if code != 0 then
    throw (IO.userError (if diagnostic.isEmpty then s!"Qiskit bridge exited with code {code}"
      else diagnostic.trimAscii.toString))
  if let some e := failure then throw e
  IO.ofExcept out.get

private def checked (result : Except String α) : IO α :=
  IO.ofExcept (result.mapError IO.userError)

/-- Load one QPY circuit into the checked LLQ intermediate representation. -/
def readIR (input : ByteArray) : IO IR.Module := do
  let data ← bridge "read" input
  let some json := String.fromUTF8? data | throw (IO.userError "invalid Qiskit bridge response")
  checked (do let packet ← Json.parse json >>= fromJson?; CircuitData.toIR packet)

/-- Compile checked LLQ to QPY, using the standard complex backend. -/
def writeIR (m : IR.Module) (bindings : IR.Bindings := []) : IO ByteArray := do
  let data ← checked (CircuitData.ofIR m bindings)
  bridge "write" (toJson data).compress.toUTF8

end LLVQM.Qiskit
