import LLVQM
import Lean.Data.Json

private def usage := "Usage: llvqm (to-qir | to-qasm | to-qiskit | inspect-qasm | inspect-qir) " ++
  "[--legacy-qir] INPUT [-o OUTPUT]\n" ++
  "Use - for standard input. Output defaults to standard output."

private def translate (mode source : String) (reader : LLVQM.QIR.ReadMode) : Except String String := do
  match mode with
  | "to-qir" => LLVQM.openQASMToQIR source
  | "to-qasm" => LLVQM.qirToOpenQASM source reader
  | "to-qiskit" =>
    let (program, outputs) := LLVQM.OpenQASM.encodeWithReadout (← LLVQM.fromQIR source reader)
    return (Lean.Json.mkObj [("qasm", .str program.render), ("outputs", Lean.toJson outputs)]).compress ++ "\n"
  | "inspect-qasm" => return reprStr (← LLVQM.fromOpenQASM source).circuit ++ "\n"
  | "inspect-qir" => return reprStr (← LLVQM.fromQIR source reader).circuit ++ "\n"
  | _ => throw usage

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  let mode :: files := args | IO.eprintln usage; return 2
  let (reader, files) := match files with
    | "--legacy-qir" :: rest => (LLVQM.QIR.ReadMode.legacy, rest)
    | _ => (LLVQM.QIR.ReadMode.strict, files)
  if reader == .legacy && !(["to-qasm", "to-qiskit", "inspect-qir"].contains mode) then
    IO.eprintln usage
    return 2
  let input :: rest := files | IO.eprintln usage; return 2
  unless rest.isEmpty || (rest matches ["-o", _]) do
    IO.eprintln usage
    return 2
  try
    let source ← if input == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile input
    match translate mode source reader with
    | .error msg =>
      IO.eprintln s!"{input}: {msg}"
      return 1
    | .ok text =>
      match rest with
      | ["-o", path] => IO.FS.writeFile path text
      | _ => IO.print text
      return 0
  catch err =>
    IO.eprintln s!"llvqm: {err}"
    return 1
