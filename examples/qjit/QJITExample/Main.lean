import QJITExample.Requests

namespace QJITExample

open LLVQM LLVQM.QJIT

/-- Construct a concrete LLQ reference without the linker, its frame, or
any of the three exported components. -/
def reference (job : Job) : Except String IR.Module := do
  let n := job.width
  let gate := if job.key == .switch then "x" else "h"
  let declarations := (List.range n).map (fun k => s!"qubit q{k}")
  let broadcast := (List.range' 1 (n - 1)).map (fun k => s!"gate cx q0 q{k}")
  let lines := ["llq 2"] ++ declarations ++ [s!"gate {gate} q0"] ++ broadcast ++
    [s!"gate x q{n - 1}", s!"measure q{n - 1}", "measure q0", "readout", "output out bit[3] 1 0 1"]
  IR.Module.parse (String.intercalate "\n" lines ++ "\n")

private def usage :=
  "Usage: llvqm-qjit (color|switch|composite|higher|erased) WIDTH [--evidence DIRECTORY]"

private def runExample (job : Job) (evidence : Option System.FilePath) :
    IO (Except String Unit) := ExceptT.run do
  let path ← IO.appPath
  let some dir := path.parent | throw "could not locate the installed qJIT host"
  let host := dir / "llvqm-qir-host"
  let direct ← liftExcept (reference job)
  let expected ← liftExcept (direct.lower >>= (StateVector.machine (fun _ => 0.25) 8).run)
  let prepared ← liftExcept (entry.prepare job)
  unless prepared.instance'.val.program == direct.program do
    throw "linked instance disagrees with the independent concrete LLQ"
  let (bits, trace) ← ExceptT.mk (prepared.artifact.invoke host 0.25)
  unless bits == expected.2 do throw "native invocation disagrees with the independent LLQ readout"
  let executed ← liftExcept (prepared.complete bits trace)
  let result := executed.response
  unless result.request.key == job.key && result.request.width == job.width &&
      result.value.bits.toArray.toList == bits do throw "the dependent result lost its type or readout"
  if let some output := evidence then
    IO.FS.createDirAll output
    IO.FS.writeFile (output / "instance.llq") prepared.instance'.val.render
    IO.FS.writeFile (output / "reference.llq") direct.render
    IO.FS.writeFile (output / "submitted.ll") prepared.artifact.text
    IO.FS.writeFile (output / "trace.txt")
      ("family=QJITExample.entry\ntheorem=QJITExample.entry_operator\n" ++
        s!"components=prepare,entangle,finish\ntype={repr job.key}\nwidth={job.width}\n" ++ trace)
  IO.eprint trace
  IO.println (String.ofList (bits.map (fun bit => if bit then '1' else '0')))

end QJITExample

def main (args : List String) : IO UInt32 := do
  let result ← try
    let (name, width, evidence) ← match args with
      | [name, width] => pure (name, width, none)
      | [name, width, "--evidence", dir] => pure (name, width, some (System.FilePath.mk dir))
      | _ => throw (IO.userError QJITExample.usage)
    match width.toNat? with
    | none => pure (.error "expected a natural-number width")
    | some n =>
      match QJITExample.request name n with
      | .error e => pure (.error e)
      | .ok job => QJITExample.runExample job evidence
  catch e => pure (.error e.toString)
  match result with
  | .ok () => return 0
  | .error e =>
    IO.eprintln e
    return 1
