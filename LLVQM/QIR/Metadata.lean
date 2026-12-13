import LLVQM.QIR.Basic
import Std.Internal.Parsec

namespace LLVQM.QIR

/-- Compatibility is opt-in and applies only to the old EntryPoint spelling. -/
inductive ReadMode where
  | strict | legacy
  deriving BEq

namespace Reader
open Std.Internal.Parsec Std.Internal.Parsec.String

def tok (s : String) := skipString s <* ws
def nat := digits <* ws

def ident : Parser String := do
  let s ← manyChars (satisfy fun c => c.isAlphanum || "_.$-".toList.contains c)
  if s.isEmpty then fail "expected LLVM identifier"
  ws
  return s

/-- LLVM strings use hexadecimal byte escapes, including for embedded quotes. -/
def stripComment (raw : String) : String := Id.run do
  if !raw.contains ';' then return raw.trimAscii.copy
  let mut quoted := false
  let mut result := ""
  for c in raw do
    if c == ';' && !quoted then break
    if c == '"' then quoted := !quoted
    result := result.push c
  return result.trimAscii.copy

private def quoted := skipChar '"' *> manyChars (satisfy (· != '"')) <* tok "\""

abbrev Attributes := Std.HashMap String (Option String)

private def attributes : Parser Attributes := do
  let mut attrs := {}
  repeat
    match ← peek? with
    | none | some '}' => break
    | some '"' =>
      let key ← quoted
      let value ← optional (tok "=" *> quoted)
      if attrs.contains key then fail s!"duplicate attribute {key}"
      attrs := attrs.insert key value
    | _ =>
      -- Standard LLVM attributes such as nounwind have no QIR meaning.
      discard ident
      discard (optional (tok "(" *> manyChars (satisfy (· != ')')) <* tok ")"))
  return attrs

private def group : Parser (Nat × Attributes) := do
  let id ← tok "attributes" *> tok "#" *> nat
  tok "="
  let attrs ← tok "{" *> attributes <* tok "}" <* eof
  return (id, attrs)

/-- Keep the ABI and both forms of function attributes until all attribute
    groups have been read. Parameter order is significant. -/
structure QISDecl where
  args : List String
  groupId : Option Nat
  inlineAttrs : Attributes

private def parameter : Parser (String × Bool) := do
  let ty ← ident
  let mods ← many ((pstring "writeonly" <|> pstring "readonly" <|> pstring "nonnull" <|>
    pstring "nocapture" <|> pstring "noundef" <|> pstring "noalias") <* ws)
  discard (optional (skipChar '%' *> ident))
  if mods.contains "readonly" && mods.contains "writeonly" then
    fail "conflicting parameter attributes"
  return (ty, mods.contains "writeonly")

private def declaration (qis : Bool) : Parser (String × String × QISDecl) := do
  tok "declare"
  let result ← ident
  skipString (if qis then "@__quantum__qis__" else "@__quantum__rt__")
  let symbol ← ident
  if qis then
    unless result == (if symbol == "read_result__body" then "i1" else "void") do
      fail s!"invalid QIS return type for '{symbol}'"
  tok "("
  let args ← if (← peek?) == some ')' then pure [] else do
    let first ← parameter
    pure (first :: (← many (tok "," *> parameter)).toList)
  tok ")"
  if qis && symbol == "mz__body" && args[1]?.map Prod.snd != some true then
    fail "mz result must be writeonly"
  discard (optional (tok "local_unnamed_addr"))
  let groupId ← optional (tok "#" *> nat)
  let inlineAttrs ← attributes <* eof
  return (symbol, result, ⟨args.map Prod.fst, groupId, inlineAttrs⟩)

private def flagRefs : Parser (List Nat) := do
  tok "!llvm.module.flags"
  tok "="
  tok "!{"
  let first ← tok "!" *> nat
  let rest ← many (tok "," *> tok "!" *> nat)
  tok "}"
  eof
  return first :: rest.toList

private def flag : Parser (String × Nat × String × String) := do
  tok "!{"
  let behavior ← tok "i32" *> nat
  let key ← tok "," *> tok "!" *> quoted
  tok ","
  if behavior == 5 || behavior == 6 then
    -- Append and AppendUnique take a metadata node, not a scalar flag.
    let node ← skipChar '!' *> manyChars any
    unless node.endsWith "}" do fail "missing module flag terminator"
    let payload := (node.dropEnd 1).toString.trimAscii.copy
    unless payload.toNat?.isSome || (payload.startsWith "{" && payload.endsWith "}") do
      fail "expected an append metadata node"
    return (key, behavior, "metadata", payload)
  let ty ← ident
  let value ← ident
  tok "}"
  eof
  return (key, behavior, ty, value)

/-- Compare decoded bytes so hex escapes cannot disguise duplicate labels. -/
private def globalString : Parser (String × Array UInt8) := do
  let name ← skipChar '@' *> ident
  tok "="
  discard (many (tok "internal" <|> tok "private" <|> tok "unnamed_addr" <|> tok "local_unnamed_addr"))
  tok "constant"
  let size ← tok "[" *> nat <* tok "x" <* tok "i8" <* tok "]"
  let data ← tok "c" *> quoted
  let mut bytes := #[]
  let mut pending := 0
  let mut value : Nat := 0
  for c in data.toUTF8.data do
    if pending > 0 then
      let ch := Char.ofNat c.toNat
      unless ch.isHexDigit do fail "invalid string escape"
      value := value * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toLower.toNat - 87)
      pending := pending - 1
      if pending == 0 then bytes := bytes.push value.toUInt8
    else if c == 92 then
      pending := 2
      value := 0
    else
      bytes := bytes.push c
  unless pending == 0 && bytes.size == size && bytes.back? == some 0 && !bytes.pop.contains 0 do
    fail "expected null-terminated output label of declared size"
  return (name, bytes)

structure Metadata where
  groups : Std.HashMap Nat Attributes := {}
  qis : Std.HashMap String QISDecl := {}
  strings : Std.HashMap String (Array UInt8) := {}
  refs : Option (List Nat) := none
  nodes : Std.HashMap Nat String := {}
  runtime : Std.HashMap String (String × QISDecl) := {}

def Metadata.add (m : Metadata) (line : String) (mode : ReadMode) : Except String Metadata := do
  if line.startsWith "attributes" then
    let (id, attrs) ← group.run line
    if m.groups.contains id then throw s!"duplicate attribute group #{id}"
    return {m with groups := m.groups.insert id attrs}
  if line.startsWith "declare" then
    if mode == .legacy then return m
    if line.contains "@__quantum__qis__" then
      let (symbol, _, decl) ← (declaration true).run line
      if m.qis.contains symbol then throw s!"duplicate QIS declaration '{symbol}'"
      return {m with qis := m.qis.insert symbol decl}
    if line.contains "@__quantum__rt__" then
      let (symbol, result, decl) ← (declaration false).run line
      if m.runtime.contains symbol then throw s!"duplicate runtime declaration '{symbol}'"
      return {m with runtime := m.runtime.insert symbol (result, decl)}
    return m
  if line.startsWith "@" then
    if let .ok (name, data) := globalString.run line then
      if m.strings.contains name then throw s!"duplicate output label global @{name}"
      return {m with strings := m.strings.insert name data}
    return m
  if line.startsWith "!llvm.module.flags" then
    if m.refs.isSome then throw "duplicate module flags"
    return {m with refs := some (← flagRefs.run line)}
  if line.startsWith "!" then
    if let .ok (id, data) := (do
        let id ← tok "!" *> nat <* tok "="
        return (id, ← manyChars any) : Parser (Nat × String)).run line then
      if m.nodes.contains id then throw "duplicate metadata node"
      return {m with nodes := m.nodes.insert id data}
    return m
  if ["source_filename", "target ", "%Qubit =", "%Result ="].any (line.startsWith ·) then return m
  throw "unsupported top-level form"

def Metadata.attrs (m : Metadata) (id : Nat) : Except String Attributes := do
  let some attrs := m.groups[id]? | throw s!"missing attributes #{id}"
  return attrs

def Metadata.checkRuntime (m : Metadata) (symbol result : String) (args : List String) :
    Except String Unit := do
  let some (actual, d) := m.runtime[symbol]? | throw s!"missing runtime declaration '{symbol}'"
  unless actual == result && d.args == args do
    throw s!"runtime declaration does not match call to '{symbol}'"
  if let some id := d.groupId then discard (m.attrs id)

private def Metadata.checkQIS (m : Metadata) (symbol : String) (angles ptrs : Nat)
    (measurement := false) (allowIrreversible := false) : Except String Unit := do
  let some d := m.qis[symbol]? | throw s!"missing QIS declaration '{symbol}'"
  unless d.args == List.replicate angles "double" ++ List.replicate ptrs "ptr" do
    throw s!"QIS declaration does not match call to '{symbol}'"
  let grouped ← match d.groupId with | some i => m.attrs i | none => pure {}
  let marker := d.inlineAttrs["irreversible"]? <|> grouped["irreversible"]?
  if measurement then
    unless marker == some none do throw "mz must have the irreversible attribute"
  else if !allowIrreversible && marker.isSome then
    throw s!"unexpected irreversible attribute on '{symbol}'"

def Metadata.checkRead (m : Metadata) : Except String Unit :=
  m.checkQIS "read_result__body" 0 1

private def Metadata.checkCall (m : Metadata) : Call → Except String Unit
  | .unitary name args qs => m.checkQIS name args.length qs.length
  | .reset _ => m.checkQIS "reset__body" 0 1 (allowIrreversible := true)
  | .barrier qs => m.checkQIS s!"barrier_{qs.length}__body" 0 qs.length

def Metadata.checkDeclarations (m : Metadata) (code : List Statement) : Except String Unit := do
  for s in code do
    match s with
    | .mz .. => m.checkQIS "mz__body" 0 2 (measurement := true)
    | .call c => m.checkCall c
    | .readBranch _ yes no => for c in yes ++ no do m.checkCall c

def Metadata.checkFlags (m : Metadata) (mode : ReadMode) : Except String Unit := do
  let some refs := m.refs | do
    if mode == .legacy && m.nodes.isEmpty then return
    throw "missing module flags"
  let mut seen : Std.HashSet String := {}
  for id in refs do
    let some data := m.nodes[id]? | throw s!"missing module flag !{id}"
    let (name, behavior, ty, value) ← flag.run data
    if seen.contains name then throw s!"duplicate module flag {name}"
    seen := seen.insert name
    match name with
    | "dynamic_qubit_management" | "dynamic_result_management" =>
      unless behavior == 1 && ty == "i1" && (value == "false" || value == "0") do
        throw "expected static resource management"
    | "qir_major_version" =>
      unless behavior == 1 && ty == "i32" && value == (if mode == .strict then "2" else "1") do
        throw "unsupported QIR major version"
    | "qir_minor_version" =>
      unless behavior == 7 && ty == "i32" && value == "0" do throw "unsupported QIR minor version"
    | "backwards_branching" =>
      if mode == .strict then
        unless behavior == 1 && ty == "i2" && value == "0" do
          throw "QIR backwards_branching must declare forward-only control flow"
    | "ir_functions" | "multiple_target_branching" | "multiple_return_points" | "arrays" |
      "writable_results" =>
      if mode == .strict then
        unless behavior == 1 && ty == "i1" && (value == "false" || value == "0") do
          throw s!"unsupported enabled or malformed QIR capability '{name}'"
    | _ =>
      -- LLVM Warning, Append, AppendUnique and Max are the permitted extensions.
      if mode == .strict && ![2, 5, 6, 7].contains behavior then
        throw s!"unsupported merge behavior {behavior} for module flag '{name}'"
      if mode == .strict && (behavior == 5 || behavior == 6) then
        if let some ref := value.toNat? then
          unless m.nodes.contains ref do throw s!"missing metadata node !{ref}"
  if mode == .strict then
    for key in ["qir_major_version", "qir_minor_version", "dynamic_qubit_management",
                "dynamic_result_management"] do
      unless seen.contains key do throw s!"missing module flag {key}"

end Reader
end LLVQM.QIR
