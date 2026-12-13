import LLVQM.QJIT.Family
import LLVQM

/-! A checked handoff from a concrete Lean family instance to a native ORC
host. The host receives ordinary QIR and never receives Lean payloads. -/
namespace LLVQM.QJIT

universe u v w z
open LLVQM.IR

/-- The prepared artifact is indexed by the checked LLQ from which it came.
Its QIR text is generated from the witnessed lowering, without file input. -/
structure Artifact (source : IR.Module) where
  private mk ::
  bindings : Bindings
  machine : LLVQM.Program
  lowered : source.lower bindings = .ok machine

def Artifact.qir (a : Artifact source) : QIR.Module := QIR.encode a.machine

def Artifact.text (a : Artifact source) : String := a.qir.render

theorem Artifact.qir_lower (a : Artifact source) : a.qir.lower = source.lower a.bindings := by
  rw [a.lowered]
  exact QIR.lower_encode a.machine

/-- Check the text at the handoff against this instance, rather than simply
accepting any well-formed QIR module with the same resource counts. -/
def Artifact.checkText (a : Artifact source) (text : String) : Except String Unit := do
  let parsed ← QIR.parse text
  unless parsed == a.qir && text == a.text do
    throw "qJIT QIR does not match the checked instance"
  let lowered ← parsed.lower
  unless lowered.circuit == a.machine.circuit do
    throw "qJIT QIR changes the checked machine circuit"

private def checkResources (source : IR.Module) : Except String Unit := do
  let p := source.program
  unless 0 < p.qubits.length && p.qubits.length ≤ 8 && p.outputs.length ≤ 8 &&
      p.publicSlots.length ≤ 64 && p.code.length ≤ 4096 do
    throw "qJIT instance exceeds the native host resource limits"
  for c in p.code do
    unless [.h, .x, .z, .cx].contains c.gate do
      throw s!"qJIT native host does not realize gate {c.gate.name}"

def Artifact.prepare (source : IR.Module) (bindings : Bindings := []) :
    Except String (Artifact source) := do
  checkResources source
  match h : source.lower bindings with
  | .error e => throw e
  | .ok machine =>
    let a : Artifact source := ⟨bindings, machine, h⟩
    unless a.qir.profile == .base do throw "qJIT native host requires terminal Base Profile QIR"
    a.checkText a.text
    return a

private def decodeBits (text : String) (n : Nat) : Except String (List Bool) := do
  let chars := text.trimAscii.toString.toList
  unless chars.length == n do throw "qJIT host returned an unexpected readout width"
  chars.mapM fun c => match c with
    | '0' => pure false
    | '1' => pure true
    | _ => throw "qJIT host returned invalid readout data"

/-- Run the artifact with a fresh native ORC session. The executable path must
identify the LLVQM native host built against the supported LLVM ABI. -/
def Artifact.invoke (a : Artifact source) (host : System.FilePath) (sample : Float) :
    IO (Except String (List Bool × String)) := do
  if !sample.isFinite || sample < 0 || sample ≥ 1 then
    return .error "qJIT measurement sample must be in [0, 1)"
  let qir := a.qir
  let args := #["--checked", toString qir.requiredQubits, toString qir.requiredResults,
    toString qir.recorded.length, toString sample.toBits]
  try
    let out ← IO.Process.output { cmd := host.toString, args } a.text
    if out.exitCode != 0 then
      return .error s!"qJIT native host exited with code {out.exitCode}: {out.stderr.trimAscii}"
    return do
      let bits ← decodeBits out.stdout qir.recorded.length
      return (bits, out.stderr)
  catch e =>
    return .error s!"qJIT could not execute the native host: {e}"

/-- Keep the checked family instance attached to the native artifact. -/
structure Prepared {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    (family : Family sig) (request : Request scope sig) where
  instance' : { m : IR.Module //
    m.program = family.program (scope.denote request.key) request.width request.args }
  artifact : Artifact instance'.val

def Family.prepare {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    (family : Family sig) (request : Request scope sig) (bindings : Bindings := []) :
    Except String (Prepared family request) := do
  unless 0 < request.width && request.width ≤ 8 do
    throw "qJIT qubit width must be between 1 and 8"
  let instance' ← family.instantiate (scope.denote request.key) request.width request.args
  let artifact ← Artifact.prepare instance'.val bindings
  return ⟨instance', artifact⟩

/-- A completed request still carries its dependent result and evidence. -/
structure Execution {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    (family : Family sig) (request : Request scope sig) where
  prepared : Prepared family request
  bits : List Bool
  nativeTrace : String
  result : sig.Result (scope.denote request.key) request.width request.args

def Prepared.complete {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    {family : Family sig} {request : Request scope sig} (p : Prepared family request)
    (bits : List Bool) (trace : String) : Except String (Execution family request) := do
  unless bits.length == p.artifact.qir.recorded.length do throw "invalid qJIT result width"
  let result ← sig.decode (scope.denote request.key) request.width request.args bits
  return ⟨p, bits, trace, result⟩

def Execution.response {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    {family : Family sig} {request : Request scope sig} (execution : Execution family request) :
    Response scope sig :=
  ⟨request, execution.result⟩

/-- Instantiate once with the scoped witness, check, lower and compile on
first use. For results in higher universes, use `prepare`, `Artifact.invoke`
and `Prepared.complete` separately to keep the higher type outside Lean's IO. -/
def Family.run {scope : Scope.{u,v}} {sig : Signature.{u,w,0}}
    (family : Family sig) (request : Request scope sig) (host : System.FilePath)
    (sample : Float) (bindings : Bindings := []) : IO (Except String (Execution family request)) :=
  ExceptT.run do
    let prepared ← liftExcept (family.prepare request bindings)
    let (bits, trace) ← ExceptT.mk (prepared.artifact.invoke host sample)
    liftExcept (prepared.complete bits trace)

end LLVQM.QJIT
