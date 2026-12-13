import LLVQM.IR

namespace LLVQM.IR

structure Diagnostic where
  line : Nat
  message : String

/-- Replay the existing decoder and elaborator only on failure to recover
    physical line numbers. The certified reader remains the acceptance path. -/
private def locateError (source : String) : Except Diagnostic Unit := do
  let rows := (source.splitOn "\n").zipIdx 1 |>.filterMap fun (line, n) =>
    let tokens := fields line
    if tokens.isEmpty then none else some (tokens, n)
  let (header, line) :: body := rows | throw ⟨1, "expected llq 1 or llq 2"⟩
  let some version := headerVersion header | throw ⟨line, "expected llq 1 or llq 2"⟩
  let statements ← body.mapM fun (tokens, n) => do
    let some stmt := decode tokens |
      throw ⟨n, s!"invalid statement: {String.intercalate " " tokens}"⟩
    unless stmt.acceptedIn version do throw ⟨n, "readout declarations require llq 2"⟩
    return (stmt, n)
  let checked ← (scanWithIndex {} (statements.map Prod.fst)).mapError fun (i, message) =>
    ⟨(statements[i]?.map Prod.snd).getD line, message⟩
  let p := checked.val
  if p.theory.isSome then
    let gateLines := statements.filterMap fun (stmt, n) => if stmt matches .gate .. then some n else none
    for call in p.code, line in gateLines do
      if let some feature := call.needs.find? (fun f => !decide (p.provides f)) then
        throw ⟨line, s!"unproved requirement for {call.gate.name}: {feature.name}"⟩

def readWithDiagnostics (source : String) : Except Diagnostic Program :=
  (read source).mapError fun message =>
    match locateError source with
    | .error diagnostic => diagnostic
    | .ok _ => ⟨1, message⟩

end LLVQM.IR
