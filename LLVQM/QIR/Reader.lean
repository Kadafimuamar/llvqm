import LLVQM.QIR.Metadata
import LLVQM.Number

/-! Reader for static LLVM assembly. Parse each instruction completely and
recover structured feedback from basic blocks using their branch targets. -/
namespace LLVQM.QIR.Reader
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Event where
  | init
  | stmt (s : Statement)
  | readBit (ssa : String) (r : Nat) (qis : Bool)
  | group (isTuple : Bool) (count : Nat) (label : Option String)
  | recordBit (r : Nat) (label : Option String)
  deriving Inhabited

inductive Terminator where
  | jump (dest : String)
  | branch (ssa yes no : String)
  | ret (isVoid : Bool)
  deriving Inhabited

inductive Line where
  | label (name : String)
  | event (e : Event)
  | term (t : Terminator)
  deriving Inhabited

private def ssa := skipChar '%' *> ident
private def target := tok "label" *> ssa
private def pointerType (legacy : String) := tok "ptr" <|> tok legacy

private def pointer (legacy : String) : Parser Nat := do
  pointerType legacy
  discard (many (tok "writeonly" <|> tok "readonly" <|> tok "nonnull" <|> tok "noundef"))
  if (← optional (tok "null")).isSome then return 0
  tok "inttoptr"
  tok "("
  tok "i64"
  -- llvm-dis prints i64 operands with the top bit set as signed integers.
  let neg ← optional (skipChar '-')
  let addr ← nat
  if addr ≥ 2^64 || (neg.isSome && addr > 2^63) then fail "address exceeds i64"
  tok "to"
  pointerType legacy
  tok ")"
  return if neg.isSome && addr != 0 then 2^64 - addr else addr

private def outputLabel : Parser (Option String) := do
  pointerType "i8*"
  discard (optional (tok "nonnull"))
  if (← optional (tok "null")).isSome then return none
  if (← optional (skipChar '@')).isSome then return some (← ident)
  tok "getelementptr"
  tok "inbounds"
  tok "("
  tok "["
  discard nat
  tok "x"
  tok "i8"
  tok "]"
  tok ","
  (tok "ptr" <|> (tok "[" *> nat *> tok "x" *> tok "i8" *> tok "]" *> tok "*"))
  let name ← skipChar '@' *> ident
  for _ in [:2] do
    tok ","
    tok "i64" <|> tok "i32"
    tok "0"
  tok ")"
  return some name

private def arguments (symbol : String) : Parser (List Float × List Nat) := do
  let mut angles := #[]
  let mut qs := #[]
  if (← peek?) != some ')' then
    repeat
      if (← optional (tok "double")).isSome then
        if !qs.isEmpty then fail "expected angles before pointers"
        angles := angles.push (← Number.llvmDouble)
        ws
      else
        let ty := if symbol == "mz__body" && qs.size == 1 then "%Result*" else "%Qubit*"
        qs := qs.push (← pointer ty)
      if (← optional (tok ",")).isNone then break
  return (angles.toList, qs.toList)

private def qisCall (symbol : String) : Parser Statement := do
  let (params, ptrs) ← arguments symbol
  match symbol, params, ptrs with
  | "mz__body", [], [q, r] => return .mz q r
  | "reset__body", [], [q] => return .call (.reset q)
  | _, [], qs =>
    if symbol == s!"barrier_{qs.length}__body" then return .call (.barrier qs)
  | _, _, _ => pure ()
  if (lookup symbol).isNone then fail s!"unsupported QIS call or signature '{symbol}'"
  return .call (.unitary symbol params ptrs)

private def invocation : Parser Event := do
  let assigned ← optional (ssa <* tok "=")
  discard (optional (tok "tail"))
  tok "call"
  if let some dest := assigned then
    tok "i1"
    let qis ← (tok "@__quantum__rt__read_result" *> pure false) <|>
      (tok "@__quantum__qis__read_result__body" *> pure true)
    let r ← tok "(" *> pointer "%Result*" <* tok ")"
    return .readBit dest r qis
  tok "void"
  skipChar '@'
  let name ← ident
  tok "("
  let e ← match name with
    | "__quantum__rt__initialize" => (tok "ptr" <|> tok "i8*") *> tok "null" *> pure Event.init
    | "__quantum__rt__result_record_output" => Event.recordBit <$> (pointer "%Result*" <* tok ",") <*> outputLabel
    | "__quantum__rt__array_record_output" | "__quantum__rt__tuple_record_output" =>
      Event.group (name == "__quantum__rt__tuple_record_output") <$>
        (tok "i64" *> nat <* tok ",") <*> outputLabel
    | _ => do
      unless name.startsWith "__quantum__qis__" do fail s!"unsupported function '{name}'"
      Event.stmt <$> qisCall (name.drop "__quantum__qis__".length).copy
  tok ")"
  return e

private def instruction : Parser Line :=
  (attempt (Line.label <$> (ident <* tok ":"))) <|>
  (do
    tok "br"
    if (← optional (tok "i1")).isSome then
      let cond ← ssa <* tok ","
      let yes ← target <* tok ","
      return .term (.branch cond yes (← target))
    return .term (.jump (← target))) <|>
  (tok "ret" *> ((tok "void" *> pure (.term (.ret true))) <|>
    (tok "i64" *> tok "0" *> pure (.term (.ret false))))) <|>
  (Line.event <$> invocation)

structure Block where
  events : Array Event
  exit : Terminator
  deriving Inhabited

abbrev Blocks := Std.HashMap String Block

/-- The first block can be unnamed. The remaining blocks must have unique
explicit labels and every block must end in a terminator. -/
private def blocks (lines : Array (Nat × String)) : Except String (String × Blocks) := do
  let mut table : Blocks := {}
  let mut name := ""
  let mut entry := ""
  let mut events := #[]
  let mut closed := false
  for (num, text) in lines do
    let line ← ((instruction <* eof).run text).mapError (s!"line {num}, " ++ ·)
    match line with
    | .label id =>
      if !closed && (!name.isEmpty || !events.isEmpty) then throw s!"unterminated block before {id}"
      if table.contains id then throw s!"duplicate label {id}"
      name := id
      closed := false
    | .event e =>
      if closed then throw s!"line {num} needs a block label"
      events := events.push e
    | .term t =>
      if closed then throw s!"extra terminator on line {num}"
      if table.isEmpty then entry := name
      table := table.insert name ⟨events, t⟩
      closed := true
      events := #[]
  unless closed do throw "missing return or branch"
  return (entry, table)

private def getBlock (table : Blocks) (id : String) : Except String Block := do
  let some b := table[id]? | throw s!"unknown or already visited block '{id}'"
  return b

private def arm (b : Block) : Except String (List Call) :=
  b.events.toList.mapM fun
    | .stmt (.call fn) => .ok fn
    | _ => .error "branch arm must contain only gates, barriers or resets"

/-- Recognize either one guarded block or a pair of blocks with a common
successor. Remove both arms so cycles and shared side entries fail closed. -/
private def diamond (table : Blocks) (r : Nat) (yes no : String) :
    Except String (Statement × String × Blocks) := do
  if yes == no then throw "identical conditional branch targets"
  let y ← getBlock table yes
  let n ← getBlock table no
  if let .jump a := y.exit then
    if a == no then return (.readBranch r (← arm y) [], no, table.erase yes)
    if let .jump b := n.exit then
      if a == b then return (.readBranch r (← arm y) (← arm n), a, (table.erase yes).erase no)
  if let .jump b := n.exit then
    if b == yes then return (.readBranch r [] (← arm n), yes, table.erase no)
  throw "expected a forward if/else with a common continuation"

private def checkBaseBlocks (entry : String) (table : Blocks) : Except String Unit := do
  let init ← getBlock table entry
  let .jump body := init.exit | throw "expected base entry branch"
  let gates ← getBlock table body
  let .jump mz := gates.exit | throw "expected base measurement block"
  let measurements ← getBlock table mz
  let .jump out := measurements.exit | throw "expected base output block"
  let output ← getBlock table out
  unless table.size == 4 && (init.events.toList matches [.init]) &&
         gates.events.all (· matches .stmt (.call _)) &&
         measurements.events.all (· matches .stmt (.mz ..)) &&
         output.events.all (· matches .group .. | .recordBit ..) &&
         (output.exit matches .ret false) do
    throw "invalid base profile block structure"

private inductive OutputType where
  | result
  | tuple (fields : List OutputType)
  | array (element : Option OutputType)
  deriving Inhabited

/-- Arrays have an element type independent of their length. An empty array
    leaves that type to be inferred from its siblings. -/
private partial def OutputType.merge (a b : OutputType) : Except String OutputType := do
  match a, b with
  | .result, .result => return .result
  | .array none, .array _ => return b
  | .array _, .array none => return a
  | .array (some x), .array (some y) => return .array (some (← x.merge y))
  | .tuple xs, .tuple ys =>
    unless xs.length == ys.length do throw "heterogeneous QIR output array"
    return .tuple (← (xs.zip ys).mapM fun (x, y) => x.merge y)
  | _, _ => throw "heterogeneous QIR output array"

private structure OutputGroup where
  remaining : Nat
  shape : OutputType

/-- Feed a complete value to its enclosing group. A completed group feeds
    its inferred type to its parent. Top-level records are independent. -/
private def addOutput (value : OutputType) :
    List OutputGroup → Except String (List OutputGroup)
  | [] => return []
  | group :: parents => do
    let shape ← match group.shape with
      | .tuple fields => pure (.tuple (value :: fields))
      | .array none => pure (.array (some value))
      | .array (some element) => pure (.array (some (← element.merge value)))
      | .result => throw "invalid QIR output group"
    if group.remaining > 1 then
      return { group with remaining := group.remaining - 1, shape } :: parents
    let shape := match shape with
      | .tuple fields => .tuple fields.reverse
      | _ => shape
    addOutput shape parents

private def labelText (metadata : Metadata) (label : Option String) : Except String String := do
  let some name := label | throw "output label cannot be null"
  let some data := metadata.strings[name]? | throw s!"invalid output label @{name}"
  let some text := String.fromUTF8? ⟨data.pop⟩ | throw s!"output label @{name} must be UTF-8"
  return text

/-- Supported label conventions address each leaf by its index in a single
    array. The LLVQM writer uses outN and MQT uses <register>_N. -/
private def readout (metadata : Metadata) (schema : String) (groups : Array (Nat × Option String))
    (recorded : Array (Nat × Option String)) : Except String (List Nat) := do
  if schema == "ordered" || schema == "" then return recorded.toList.map Prod.fst
  if groups.isEmpty && recorded.isEmpty then return []
  let #[(count, label)] := groups | throw "expected a single indexed QIR output group"
  unless count == recorded.size do throw "indexed QIR output group size does not match its results"
  let group ← labelText metadata label
  let stem := if schema == "llvqm" then group else group ++ "_"
  let indexed ← recorded.toList.mapM fun (result, label) => do
    let text ← labelText metadata label
    let some suffix := text.dropPrefix? stem | throw s!"unsupported indexed QIR output label '{text}'"
    let some i := suffix.toString.toNat? | throw s!"expected a QIR output index in label '{text}'"
    return (i, result)
  let ordered := indexed.mergeSort (fun a b => a.1 ≤ b.1)
  unless ordered.zipIdx.all (fun ((i, _), position) => i == position) do
    throw "QIR output labels must give each index exactly once"
  return ordered.map Prod.snd

private def recover (entry : String) (table : Blocks) (metadata : Metadata)
    (mode : ReadMode) (isVoid : Bool) (schema : String) :
    Except String (List Statement × List Nat) := do
  let mut remaining := table
  let mut next := entry
  let mut body := #[]
  let mut recorded := #[]
  let mut groups := #[]
  let mut initialized := false
  let mut labels : Std.HashSet (Array UInt8) := {}
  let mut recording := false
  let mut pending := 0
  let mut outputStack := []
  for _ in [:table.size] do
    let b ← getBlock remaining next
    remaining := remaining.erase next
    let mut test := none
    for e in b.events do
      if test.isSome then throw "read_result must immediately precede its branch"
      if recording then
        unless e matches .group .. | .recordBit .. do throw "instruction after output recording"
      if mode == .strict then
        match e with
        | .group _ _ label | .recordBit _ label =>
          let some name := label | throw "output label cannot be null"
          let some data := metadata.strings[name]? | throw s!"invalid output label @{name}"
          if labels.contains data then throw s!"duplicate output label @{name}"
          labels := labels.insert data
        | _ => pure ()
      match e with
      | .init =>
        if mode == .strict then metadata.checkRuntime "initialize" "void" ["ptr"]
        if initialized || next != entry || !body.isEmpty then throw "initialization must occur once at entry"
        initialized := true
      | .stmt stmt => body := body.push stmt
      | .readBit id r qis =>
        if mode == .strict then
          if qis then metadata.checkRead else metadata.checkRuntime "read_result" "i1" ["ptr"]
        test := some (id, r)
      | .group isTuple n label =>
        if mode == .strict then
          let name := if isTuple then "tuple_record_output" else "array_record_output"
          metadata.checkRuntime name "void" ["i64", "ptr"]
        recording := true
        if schema == "ordered" then
          let shape := if isTuple then OutputType.tuple [] else .array none
          outputStack ← if n == 0 then addOutput shape outputStack else
            pure (⟨n, shape⟩ :: outputStack)
        else
          pending := (pending - 1) + n
        groups := groups.push (n, label)
      | .recordBit r label =>
        if mode == .strict then metadata.checkRuntime "result_record_output" "void" ["ptr", "ptr"]
        recording := true
        if schema == "ordered" then
          outputStack ← addOutput .result outputStack
        else
          pending := pending - 1
        recorded := recorded.push (r, label)
    match b.exit, test with
    | .ret voidRet, none =>
      if voidRet != isVoid then throw "mismatched return type"
      if mode == .strict && !initialized then throw "missing initialization at entry"
      unless remaining.isEmpty do throw "unreachable blocks"
      if pending != 0 || !outputStack.isEmpty then throw "incomplete output group"
      return (body.toList, ← readout metadata schema groups recorded)
    | .jump dest, none => next := dest
    | .branch id yes no, some (id', r) =>
      if id != id' then throw "branch condition does not match read_result"
      let (stmt, join, rest) ← diamond remaining r yes no
      remaining := rest
      next := join
      body := body.push stmt
    | _, _ => throw "expected read_result followed by its conditional branch"
  throw "control flow did not reach a return"

private def header : Parser (Bool × Nat) := do
  tok "define"
  let isVoid ← (tok "i64" *> pure false) <|> (tok "void" *> pure true)
  skipChar '@'
  discard ident
  tok "("
  tok ")"
  discard (optional (tok "local_unnamed_addr"))
  let group ← tok "#" *> nat
  tok "{"
  eof
  return (isVoid, group)

private def count (attrs : Attributes) (key : String) : Except String Nat := do
  let some (some s) := attrs[key]? | throw s!"missing '{key}' attribute"
  let some n := s.toNat? | throw s!"expected a natural number for '{key}'"
  if n ≥ 2^64 then throw "resource count exceeds 64 bits"
  return n

def readModule (source : String) (mode : ReadMode) : Except String Module := do
  let mut inside := false
  let mut signature := none
  let mut metadata : Metadata := {}
  let mut body := #[]
  let lines := source.splitOn "\n"
  for raw in lines, i in [1:lines.length+1] do
    let line := stripComment raw
    if line.isEmpty then continue
    if inside then
      if line == "}" then inside := false
      else body := body.push (i, line)
    else if line.startsWith "define" then
      if signature.isSome then throw "expected just one defined function"
      signature := some (← (header.run line).mapError (s!"line {i}, " ++ ·))
      inside := true
    else
      metadata ← (metadata.add line mode).mapError (s!"line {i}, " ++ ·)
  if inside then throw "unterminated entry point"
  let some (isVoid, id) := signature | throw "missing QIR entry point"
  let attrs ← metadata.attrs id
  let strict := mode == .strict
  if strict && isVoid then throw "QIR 2 entry point must return i64"
  let marker := if strict then "entry_point" else "EntryPoint"
  unless attrs[marker]? == some none do throw s!"missing '{marker}' marker"
  let schema ← if strict then do
    let some schema := attrs["output_labeling_schema"]?.join | throw "missing output labeling schema"
    unless ["llvqm", "labeled", "ordered"].contains schema do
      throw s!"unsupported QIR output labeling schema '{schema}'"
    pure schema
  else pure ""
  metadata.checkFlags mode
  let q ← count attrs (if strict then "required_num_qubits" else "requiredQubits")
  let r ← count attrs (if strict then "required_num_results" else "requiredResults")
  let (entry, table) ← blocks body
  let (code, outputs) ← recover entry table metadata mode isVoid schema
  let profile ← match attrs["qir_profiles"]? with
    | some (some "base_profile") => pure Profile.base
    | some (some "adaptive_profile") => pure Profile.adaptive
    | none =>
      if strict then throw "missing profile"
      else pure (if isBase code then Profile.base else Profile.adaptive)
    | _ => throw "unsupported profile"
  if strict then
    if profile == .base then checkBaseBlocks entry table
    metadata.checkDeclarations code
  return ⟨profile, q, r, code, outputs⟩

end LLVQM.QIR.Reader

namespace LLVQM.QIR

def parse (source : String) (mode : ReadMode := .strict) : Except String Module :=
  Reader.readModule source mode

end LLVQM.QIR
