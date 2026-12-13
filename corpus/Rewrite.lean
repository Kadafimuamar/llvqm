import LLVQM.IR.RuleProofs

open Lean LLVQM.IR

private structure Job where
  input : String
  output : String
  trace : String
  checkpoint : Option String := none
  deriving FromJson

private structure TraceRow where
  position : Nat
  wire : Nat
  first : Option String
  second : String
  deriving FromJson, ToJson

private structure Trace where
  schema_version : Nat
  rule : String
  steps : List TraceRow
  deriving FromJson, ToJson

private def checked (result : Except String α) : IO α :=
  IO.ofExcept (result.mapError IO.userError)

private def TraceRow.step (row : TraceRow) (params : List String) : Except String Rule.RzStep := do
  let first ← row.first.mapM fun text => do
    let some first := angle? params text | throw "invalid first trace angle"
    pure first
  let some second := angle? params row.second | throw "invalid second trace angle"
  return ⟨row.position, row.wire, first, second⟩

private def validateRewrite (original rewritten : Program) (rule : Rule) (count : Nat) :
    Except String LLVQM.IR.Module := do
  unless decide ({ rewritten with code := original.code } = original) do
    throw "rewrite changed declarations or ordered readout"
  unless original.assumptions == rewritten.assumptions do
    throw "rewrite changed the coefficient assumptions"
  if count != 0 then
    for requirement in rule.requires do
      unless decide (original.provides requirement) do
        throw s!"input lacks the coefficient feature {requirement.name}"
  rewritten.validate

private def runJob (mode : String) (rule : Rule) (job : Job) : IO Unit := do
  let original ← checked (LLVQM.IR.Module.parse (← IO.FS.readFile job.input))
  let start ← IO.monoNanosNow
  let (rewritten, trace) ← if mode == "rewrite" then do
    let (p, steps) := Rule.rewriteRz original.program
    let rows := steps.map fun step =>
      TraceRow.mk step.position step.wire (step.first.map Angle.render) step.second.render
    pure (p, Trace.mk 2 rule.name rows)
  else do
    let trace ← checked (Json.parse (← IO.FS.readFile job.trace) >>= fromJson? (α := Trace))
    unless (trace.schema_version == 1 || trace.schema_version == 2) && trace.rule == rule.name do
      throw (IO.userError "unexpected trace schema or rule")
    let steps ← checked (trace.steps.mapM (·.step original.program.params))
    let p ← checked (Rule.replayRz original.program steps (legacy := trace.schema_version == 1))
    pure (p, trace)
  let result ← checked (validateRewrite original.program rewritten rule trace.steps.length)
  let elapsed := (← IO.monoNanosNow) - start
  let output := result.render
  let traceText := if mode == "rewrite" then some ((toJson trace).compress ++ "\n") else none
  let measurement := [("steps", toJson trace.steps.length), ("elapsed_ns", toJson elapsed)]
  if let some checkpoint := job.checkpoint then
    let staging := job.output ++ ".checkpoint"
    let data := Json.mkObj (measurement ++ [("output", toJson output), ("trace", toJson traceText)])
    -- The staging path belongs to this process attempt, on the same filesystem.
    IO.FS.writeFile staging data.compress
    IO.FS.rename staging checkpoint
  else
    IO.FS.writeFile job.output output
    if let some text := traceText then IO.FS.writeFile job.trace text
  IO.println (Json.mkObj measurement).compress

def main (args : List String) : IO Unit := do
  let [mode, ruleFile, jobsFile] := args |
    throw (IO.userError "usage: Rewrite.lean rewrite|replay RULE.json JOBS.json")
  unless mode == "rewrite" || mode == "replay" do throw (IO.userError "unknown rewrite pilot mode")
  let input ← checked (Rule.parse (← IO.FS.readFile ruleFile))
  let certified := Rule.certifiedMergeRz
  unless decide (input.rule = certified.candidate.rule) do
    throw (IO.userError "rule has no certificate in the pilot catalog")
  let jobs ← checked (Json.parse (← IO.FS.readFile jobsFile) >>= fromJson? (α := List Job))
  for job in jobs do
    runJob mode input.rule job
