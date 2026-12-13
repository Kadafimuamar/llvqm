import LLVQM
import LLVQM.IR.Diagnostics
import LLVQM.IR.PassCore

open LLVQM

private def usage := "LLVQM IR (.llq) and quantum circuit transpiler\n" ++
  "Usage: llvqm (inspect-ir | to-ir | to-qir | to-qasm | to-qiskit) " ++
  "[--from ir|qir|qasm|qiskit] [--bind NAME=ANGLE] [--legacy-qir] [--binary64-qasm] INPUT [-o OUTPUT]\n" ++
  "       llvqm verify INPUT\n" ++
  "       llvqm opt [--passes=PIPELINE] [--verify-each] [--time-passes] [--json]\n" ++
  "                 [--print-ir-before-all] [--print-ir-after-all] INPUT [-o OUTPUT]\n" ++
  "       llvqm opt --print-passes\n" ++
  "       llvqm --version\n" ++
  "verify and opt accept LLQ input. PIPELINE is a comma-separated list of passes.\n" ++
  "Formats: .llq (IR), .ll (QIR), .qasm (OpenQASM 3), .qpy (Qiskit).\n" ++
  "Use - for standard input and --from for non-IR streams. Output defaults to standard output."

private def inspectIR (p : IR.Program) : String := Id.run do
  let features (fs : List IR.Feature) :=
    if fs.isEmpty then "none" else String.intercalate ", " (fs.map IR.Feature.name)
  let mut lines := #[s!"LLVQM IR {if p.readout.isSome then 2 else 1}, theory {p.theory.getD "(inferred)"}",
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
  for r in p.outputRegisters do
    lines := lines.push s!"output {r.name} {r.shape} {r.slots}"
  return String.intercalate "\n" (lines.push s!"readout: {p.publicWires}").toList ++ "\n"

private inductive Format where
  | ir | qir | qasm | qiskit
  deriving BEq

private def Format.parse : String → Option Format
  | "ir" | "llq" => some .ir
  | "qir" => some .qir
  | "qasm" => some .qasm
  | "qiskit" | "qpy" => some .qiskit
  | _ => none

private def Format.ofPath (path : String) : Option Format :=
  if path.endsWith ".llq" then some .ir
  else if path.endsWith ".ll" then some .qir
  else if path.endsWith ".qasm" then some .qasm
  else if path.endsWith ".qpy" then some .qiskit
  else none

private inductive Command where
  | inspect (format : Format)
  | convert (target : Format)

private def Command.parse : String → Option Command
  | "inspect-ir" | "inspect-llq" => some (.inspect .ir)
  | "inspect-qir" => some (.inspect .qir)
  | "inspect-qasm" => some (.inspect .qasm)
  | "to-ir" | "to-llq" => some (.convert .ir)
  | "to-qir" => some (.convert .qir)
  | "to-qasm" => some (.convert .qasm)
  | "to-qiskit" => some (.convert .qiskit)
  | _ => none

private def Command.sourceFormat (cmd : Command) (input : String) : Format :=
  match cmd with
  | .inspect format => format
  | .convert _ => (Format.ofPath input).getD .ir

private structure Options where
  format : Option Format := none
  bindings : IR.Bindings := []
  reader : QIR.ReadMode := .strict
  binaryQASM : Option Bool := none

private def options (o : Options) : List String → Except String (Options × List String)
  | "--from" :: name :: rest => do
    let some format := Format.parse name | throw usage
    unless o.format.isNone do throw usage
    options {o with format := some format} rest
  | "--bind" :: pair :: rest => do
    let [name, value] := pair.splitOn "=" | throw "expected --bind NAME=ANGLE"
    options {o with bindings := (name, value) :: o.bindings} rest
  | "--legacy-qir" :: rest => options {o with reader := .legacy} rest
  | "--exact-qasm" :: rest => do
    if o.binaryQASM == some true then throw "conflicting OpenQASM numeric modes"
    options {o with binaryQASM := some false} rest
  | "--binary64-qasm" :: rest => do
    if o.binaryQASM == some false then throw "conflicting OpenQASM numeric modes"
    options {o with binaryQASM := some true} rest
  | args => .ok (o, args)

private def validateOptions (cmd : Command) (format : Format) (o : Options) : Except String Unit := do
  if o.reader == .legacy && format != .qir then throw "--legacy-qir requires QIR input"
  if o.binaryQASM.isSome && format != .qasm then
    unless cmd matches .convert .qasm do throw "OpenQASM numeric modes require OpenQASM input or output"
  if !o.bindings.isEmpty then
    match cmd with
    | .convert target =>
      unless format == .ir && target != .ir do
        throw "--bind requires LLQ input and an external output format"
    | .inspect _ => throw "--bind requires a conversion"

private def checked (result : Except String α) : IO α :=
  IO.ofExcept (result.mapError IO.userError)

private def textInput (input : ByteArray) : Except String String := do
  let some source := String.fromUTF8? input | throw "expected UTF-8 text input"
  return source

private def loadIR (format : Format) (input : ByteArray) (o : Options) : IO IR.Dynamic.CheckedInput :=
  match format with
  | .ir => checked (textInput input >>= readCheckedLLQ)
  | .qasm => checked (textInput input >>= (OpenQASM.readCheckedIR · (o.binaryQASM == some true)))
  | .qir => checked (textInput input >>= (QIR.readCheckedIR · o.reader))
  | .qiskit => IR.Dynamic.CheckedInput.static <$> Qiskit.readIR input

private def emitIR (cmd : Command) (m : IR.Module) (o : Options) : IO ByteArray := do
  match cmd with
  | .inspect _ => return (inspectIR m.program).toUTF8
  | .convert .ir => return (toIR m).toUTF8
  | .convert .qasm =>
    let encoded := if o.binaryQASM == some true then m.toBinaryOpenQASM o.bindings else m.toOpenQASM o.bindings
    return (← checked encoded).render.toUTF8
  | .convert .qir => return (← checked (m.toQIR o.bindings)).render.toUTF8
  | .convert .qiskit => Qiskit.writeIR m o.bindings

private def emitDynamic (cmd : Command) (m : IR.Dynamic.Module) (o : Options) : IO ByteArray := do
  match cmd with
  | .inspect _ =>
    let p := m.program.gateProjection
    let features := String.intercalate ", " (p.assumptions.map IR.Feature.name)
    return (s!"LLVQM IR 3, dynamic\nassumed features: {features}\n" ++ m.render).toUTF8
  | .convert .ir => return m.render.toUTF8
  | .convert .qasm =>
    return (← checked (m.toOpenQASM o.bindings (o.binaryQASM == some true))).render.toUTF8
  | .convert .qir => return (← checked (m.toQIR o.bindings)).render.toUTF8
  | .convert .qiskit => throw (IO.userError "QPY output does not support llq 3")

private def readInput (path : String) : IO ByteArray :=
  if path == "-" then do (← IO.getStdin).readBinToEnd else IO.FS.readBinFile path

private def writeOutput (path : Option String) (data : ByteArray) : IO Unit := do
  if let some path := path then IO.FS.writeBinFile path data
  else
    let out ← IO.getStdout
    out.write data
    out.flush

private structure OptOptions where
  input : Option String := none
  output : Option String := none
  passes : Option (List IR.Pass) := none
  verifyEach : Bool := false
  timePasses : Bool := false
  json : Bool := false
  printBefore : Bool := false
  printAfter : Bool := false

private def optOptions (o : OptOptions) : List String → Except String OptOptions
  | [] => .ok o
  | "-o" :: path :: rest => do
    unless o.output.isNone do throw "duplicate -o"
    optOptions {o with output := some path} rest
  | "--verify-each" :: rest => optOptions {o with verifyEach := true} rest
  | "--time-passes" :: rest => optOptions {o with timePasses := true} rest
  | "--json" :: rest => optOptions {o with json := true} rest
  | "--print-ir-before-all" :: rest => optOptions {o with printBefore := true} rest
  | "--print-ir-after-all" :: rest => optOptions {o with printAfter := true} rest
  | arg :: rest => do
    if let some pipeline := arg.dropPrefix? "--passes=" then
      unless o.passes.isNone do throw "duplicate --passes"
      optOptions {o with passes := some (← IR.Pass.parsePipeline pipeline.toString)} rest
    else
      if arg != "-" && arg.startsWith "-" then throw s!"unknown opt option '{arg}'"
      unless o.input.isNone do throw "expected just one LLQ input"
      optOptions {o with input := some arg} rest

private def timed (enabled : Bool) (stage : String) (work : Unit → IO α) : IO α := do
  if !enabled then return ← work ()
  let start ← IO.monoNanosNow
  try work () finally
    let ns := (← IO.monoNanosNow) - start
    IO.eprintln s!"{stage}: {ns} ns"

private def runPipeline (m : IR.Module) (o : OptOptions) : IO IR.Module := do
  let passes := o.passes.getD []
  let mut p := m.program
  let mut verified := m
  let mut stage := "output"
  for pass in passes, i in [:passes.length] do
    stage := s!"pass {i + 1} ({pass.name})"
    if o.printBefore then IO.eprint s!"IR before {stage}\n{p.render}"
    p ← timed o.timePasses stage fun _ => pure (pass.run p)
    if o.printAfter then IO.eprint s!"IR after {stage}\n{p.render}"
    if o.verifyEach then
      verified ← timed o.timePasses s!"verify after {stage}" fun _ =>
        checked (p.validate.mapError (s!"{stage}: " ++ ·))
  if o.verifyEach || passes.isEmpty then return verified
  timed o.timePasses "verify output" fun _ =>
    checked (p.validate.mapError (s!"after {stage}: " ++ ·))

private def optimizerJSON (m : IR.Module) : String := Id.run do
  let p := m.program
  let gates := p.code.map fun call => Lean.Json.mkObj
    [("name", Lean.toJson call.gate.name), ("angles", Lean.toJson (call.args.map IR.Angle.render)),
     ("wires", Lean.toJson call.wires)]
  let result := Lean.Json.mkObj
    [("schema_version", Lean.toJson (1 : Nat)), ("llq", Lean.toJson m.render),
     ("gate_names", Lean.toJson (Gate.all.map Gate.name)), ("qubits", Lean.toJson p.qubits),
     ("gates", Lean.toJson gates), ("measurements", Lean.toJson p.outputs.length),
     ("outputs", Lean.toJson p.publicWires)]
  return result.compress ++ "\n"

private def processLLQ (input : String) (opt : Option OptOptions) : IO UInt32 := do
  let timing := opt.any (·.timePasses)
  try
    let source ← timed timing "read input" fun _ => do checked (textInput (← readInput input))
    if IR.Dynamic.isSource source then
      if opt.isSome then throw (IO.userError "opt does not support llq 3")
      match IR.Dynamic.Module.parse source with
      | .ok _ => return 0
      | .error error =>
        IO.eprintln s!"{input}:{error.line}: error: {error.message}"
        return 1
    let result ← timed timing "parse and check input" fun _ => pure (IR.readWithDiagnostics source)
    let program ← match result with
      | .ok program => pure program
      | .error error =>
        IO.eprintln s!"{input}:{error.line}: error: {error.message}"
        return 1
    let m ← timed timing "verify canonical input" fun _ => checked program.validate
    if let some o := opt then
      let output ← runPipeline m o
      timed timing "write output" fun _ =>
        writeOutput o.output (if o.json then optimizerJSON output else output.render).toUTF8
    return 0
  catch err =>
    IO.eprintln s!"{input}: error: {err}"
    return 1

private def runOpt (args : List String) : IO UInt32 := do
  if args == ["--print-passes"] then
    for pass in IR.Pass.all do IO.println pass.name
    return 0
  match optOptions {} args with
  | .ok o =>
    let some input := o.input | IO.eprintln usage; return 2
    processLLQ input (some o)
  | .error error => IO.eprintln s!"opt: error: {error}"; return 2

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then
    IO.println s!"llvqm (Lean {Lean.versionString}, {Lean.githash})"
    return 0
  if args == ["--help"] || args == ["-h"] || args == ["verify", "--help"] || args == ["opt", "--help"] then
    IO.println usage
    return 0
  let mode :: files := args | IO.eprintln usage; return 2
  if mode == "verify" then
    let [input] := files | IO.eprintln usage; return 2
    if input != "-" && input.startsWith "-" then IO.eprintln usage; return 2
    return ← processLLQ input none
  if mode == "opt" then return ← runOpt files
  let some cmd := Command.parse mode | IO.eprintln usage; return 2
  let .ok (o, input :: rest) := options {} files | IO.eprintln usage; return 2
  unless rest.isEmpty || (rest matches ["-o", _]) do
    IO.eprintln usage
    return 2
  let format := o.format.getD (cmd.sourceFormat input)
  try
    checked (validateOptions cmd format o)
    let source ← readInput input
    let ir ← loadIR format source o
    let output ← match ir with
      | .static m => emitIR cmd m o
      | .dynamic m => emitDynamic cmd m o
    writeOutput (rest[1]?) output
    return 0
  catch err =>
    IO.eprintln s!"{input}: {err}"
    return 1
