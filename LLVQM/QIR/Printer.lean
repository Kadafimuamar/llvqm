import LLVQM.QIR.Basic
import LLVQM.Number

namespace LLVQM.QIR

private def ptr (n : Nat) : String :=
  if n == 0 then "ptr null" else s!"ptr inttoptr (i64 {n} to ptr)"

private structure Writer where
  lines : Array String := #[]
  declarations : Array String := #[]

private abbrev Emit := StateM Writer

private def line (s : String) : Emit Unit :=
  modify fun w => { w with lines := w.lines.push s }

private def declare (s : String) : Emit Unit := do
  unless (← get).declarations.contains s do
    modify fun w => { w with declarations := w.declarations.push s }

private def call (name : String) (args : List String) : Emit Unit :=
  line s!"  call void @{name}({String.intercalate ", " args})"

private def qis (symbol : String) (angles : List Float) (qs : List Nat) : Emit Unit := do
  let name := "__quantum__qis__" ++ symbol
  let types := angles.map (fun _ => "double") ++ qs.map (fun _ => "ptr")
  declare s!"declare void @{name}({String.intercalate ", " types})"
  call name (angles.map (fun a => "double " ++ Number.render a) ++ qs.map ptr)

private def emitCall : Call → Emit Unit
  | .unitary symbol args qs => qis symbol args qs
  | .reset q => qis "reset__body" [] [q]
  | .barrier qs => qis s!"barrier_{qs.length}__body" [] qs

private def gotoBlock (label : String) : Emit Unit := do
  line s!"  br label %{label}"
  line ""
  line (label ++ ":")

private def emitStmt (idx : Nat) : Statement → Emit Unit
  | .call fn => emitCall fn
  | .mz q r => do
    declare "declare void @__quantum__qis__mz__body(ptr, ptr writeonly) #1"
    call "__quantum__qis__mz__body" [ptr q, ptr r]
  | .readBranch r yes no => do
    declare "declare i1 @__quantum__rt__read_result(ptr readonly)"
    line s!"  %test{idx} = call i1 @__quantum__rt__read_result({ptr r})"
    line s!"  br i1 %test{idx}, label %one{idx}, label %zero{idx}"
    line ""
    line s!"one{idx}:"
    yes.forM emitCall
    line s!"  br label %join{idx}"
    line ""
    line s!"zero{idx}:"
    no.forM emitCall
    gotoBlock s!"join{idx}"

private def emitBody (m : Module) : Emit Unit := do
  line "define i64 @main() #0 {"
  line "entry:"
  declare "declare void @__quantum__rt__initialize(ptr)"
  call "__quantum__rt__initialize" ["ptr null"]
  gotoBlock "body"
  let mut inMeasurements := false
  for stmt in m.body, i in [:m.body.length] do
    if m.profile == .base && !inMeasurements && (stmt matches .mz ..) then
      gotoBlock "measurements"
      inMeasurements := true
    emitStmt i stmt
  if m.profile == .base && !inMeasurements then gotoBlock "measurements"
  gotoBlock "output"
  declare "declare void @__quantum__rt__array_record_output(i64, ptr)"
  call "__quantum__rt__array_record_output" [s!"i64 {m.recorded.length}", "ptr @out"]
  for r in m.recorded, i in [:m.recorded.length] do
    declare "declare void @__quantum__rt__result_record_output(ptr, ptr)"
    call "__quantum__rt__result_record_output" [ptr r, s!"ptr @out{i}"]
  line "  ret i64 0"
  line "}"

private def label (name : String) : String :=
  s!"@{name} = internal constant [{name.length + 1} x i8] c\"{name}\\00\""

private def flags := [
  "!llvm.module.flags = !{!0, !1, !2, !3}",
  "!0 = !{i32 1, !\"qir_major_version\", i32 2}",
  "!1 = !{i32 7, !\"qir_minor_version\", i32 0}",
  "!2 = !{i32 1, !\"dynamic_qubit_management\", i1 false}",
  "!3 = !{i32 1, !\"dynamic_result_management\", i1 false}"]

/-- Emit QIR 2.0 with static opaque pointers, one entry point, and a flat,
labeled array of output bits in readout order. -/
def Module.render (m : Module) : String :=
  let w := (emitBody m).run {} |>.2
  let profile := if m.profile == .base then "base_profile" else "adaptive_profile"
  let attrs := "attributes #0 = { \"entry_point\" " ++
    s!"\"qir_profiles\"=\"{profile}\" \"output_labeling_schema\"=\"llvqm\" " ++
    s!"\"required_num_qubits\"=\"{m.requiredQubits}\" \"required_num_results\"=\"{m.requiredResults}\"" ++ " }"
  let labels := label "out" :: m.recorded.mapIdx (fun i _ => label s!"out{i}")
  let irreversible := if m.body.any (· matches .mz ..) then ["attributes #1 = { \"irreversible\" }"] else []
  String.intercalate "\n" (labels ++ [""] ++ w.lines.toList ++ [""] ++
    w.declarations.toList ++ ["", attrs] ++ irreversible ++ [""] ++ flags ++ [""])

end LLVQM.QIR
