import LLVQM
import Lean.Data.Json

open LLVQM

private def usage := "LLVQM IR (.llq) and quantum circuit transpiler\n" ++
  "Usage: llvqm (inspect-ir | to-ir | to-qir | to-qasm | to-qiskit | inspect-qasm | inspect-qir) " ++
  "[--from ir|qasm|qir] [--bind NAME=ANGLE] [--legacy-qir] INPUT [-o OUTPUT]\n" ++
  "Use - for standard input. Output defaults to standard output.\n" ++
  "to-ir accepts .llq, .ll and .qasm. Use --from for streams. inspect-llq aliases inspect-ir."

private def inspectIR (p : IR.Program) : String := Id.run do
  let features (fs : List IR.Feature) :=
    if fs.isEmpty then "none" else String.intercalate ", " (fs.map IR.Feature.name)
  let mut lines := #[s!"LLVQM IR 1, theory {p.theory.getD "(inferred)"}",
    s!"required features: {features p.needs}", s!"assumed features: {features p.assumptions}",
    if decide p.Standard then "standard complex model available"
    else "checked conditionally, model existence is a separate proof"]
  for (s,n) in p.ops.reverse do lines := lines.push s!"op {s} {n}"
  for e in p.laws.reverse do
    lines := lines.push s!"axiom {e.vars} {String.intercalate " " e.lhs} = {String.intercalate " " e.rhs}"
  lines := lines ++ #[s!"h: {String.intercalate " " p.hTerm}", s!"angles: {p.params.reverse}",
    s!"qubits: {p.qubits}"]
  for c in p.code do
    lines := lines.push (String.intercalate " " (["gate", c.gate.name] ++
      c.args.map IR.Angle.render ++ c.wires.map toString))
  return String.intercalate "\n" (lines.push s!"readout: {p.outputs}").toList ++ "\n"

private structure Options where
  format : Option String := none
  bindings : IR.Bindings := []
  reader : QIR.ReadMode := .strict

private def options (o : Options) : List String → Except String (Options × List String)
  | "--from" :: f :: rest => do
    unless o.format.isNone && ["ir", "qir", "qasm"].contains f do throw usage
    options {o with format := some f} rest
  | "--bind" :: pair :: rest => do
    let [name, value] := pair.splitOn "=" | throw "expected --bind NAME=ANGLE"
    options {o with bindings := (name, value) :: o.bindings} rest
  | "--legacy-qir" :: rest => options {o with reader := .legacy} rest
  | args => .ok (o, args)

private def inputFormat (mode input : String) : String :=
  if mode == "inspect-ir" || mode == "inspect-llq" || input.endsWith ".llq" then "ir"
  else if mode == "to-ir" then
    if input.endsWith ".ll" then "qir" else if input.endsWith ".qasm" then "qasm" else "ir"
  else if mode == "to-qir" || mode == "inspect-qasm" then "qasm"
  else "qir"

private def qiskit (p : Program) : String :=
  let (program, outputs) := OpenQASM.encodeWithReadout p
  (Lean.Json.mkObj [("qasm", .str program.render), ("outputs", Lean.toJson outputs)]).compress ++ "\n"

private def translate (mode format source : String) (o : Options) : Except String String := do
  if o.reader == .legacy && format != "qir" then throw "--legacy-qir requires QIR input"
  if !o.bindings.isEmpty && !(format == "ir" && ["to-qasm", "to-qir", "to-qiskit"].contains mode)
    then throw "--bind is only available when compiling LLVQM IR"
  match mode, format with
  | "inspect-ir", "ir" | "inspect-llq", "ir" => return inspectIR (← fromIR source).program
  | "to-ir", "ir" => return toIR (← fromIR source)
  | "to-ir", "qir" => qirToIR source o.reader
  | "to-ir", "qasm" => openQASMToIR source
  | "to-qir", "ir" => irToQIR source o.bindings
  | "to-qasm", "ir" => irToOpenQASM source o.bindings
  | "to-qiskit", "ir" => return qiskit (← (← fromIR source).lower o.bindings)
  | "to-qir", "qasm" => openQASMToQIR source
  | "to-qasm", "qir" => qirToOpenQASM source o.reader
  | "to-qiskit", "qir" => return qiskit (← fromQIR source o.reader)
  | "inspect-qasm", "qasm" => return reprStr (← fromOpenQASM source).circuit ++ "\n"
  | "inspect-qir", "qir" => return reprStr (← fromQIR source o.reader).circuit ++ "\n"
  | _, _ => throw usage

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  let mode :: files := args | IO.eprintln usage; return 2
  let .ok (o, input :: rest) := options {} files | IO.eprintln usage; return 2
  unless rest.isEmpty || (rest matches ["-o", _]) do
    IO.eprintln usage
    return 2
  let format := o.format.getD (inputFormat mode input)
  try
    let source ← if input == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile input
    match translate mode format source o with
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
