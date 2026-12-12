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

/-- Parse the measurement ABI independently of similarly named declarations. -/
private def measurement : Parser (Option Nat × Attributes) := do
  tok "declare"
  tok "void"
  tok "@__quantum__qis__mz__body"
  tok "("
  tok "ptr"
  discard (many (tok "nonnull" <|> tok "noundef"))
  tok ","
  tok "ptr"
  let modifiers ← many ((pstring "writeonly" <|> pstring "nonnull" <|> pstring "noundef") <* ws)
  unless modifiers.contains "writeonly" do fail "mz result must be writeonly"
  tok ")"
  let id ← optional (tok "#" *> nat)
  let inlineAttrs ← attributes <* eof
  return (id, inlineAttrs)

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
  mz : Option (Option Nat × Attributes) := none
  strings : Std.HashMap String (Array UInt8) := {}
  refs : Option (List Nat) := none
  nodes : Std.HashMap Nat String := {}

def Metadata.add (m : Metadata) (line : String) (mode : ReadMode) : Except String Metadata := do
  if line.startsWith "attributes" then
    let (id, attrs) ← group.run line
    if m.groups.contains id then throw s!"duplicate attribute group #{id}"
    return {m with groups := m.groups.insert id attrs}
  if line.startsWith "declare" then
    if mode == .strict && line.contains "@__quantum__qis__mz__body" then
      if m.mz.isSome then throw "duplicate mz declaration"
      return {m with mz := some (← measurement.run line)}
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

def Metadata.checkMeasurement (m : Metadata) : Except String Unit := do
  let some (id, inlineAttrs) := m.mz | throw "missing mz declaration"
  let grouped ← match id with | some i => m.attrs i | none => pure {}
  unless grouped["irreversible"]? == some none || inlineAttrs["irreversible"]? == some none do
    throw "mz must have the irreversible attribute"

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
    | _ => pure ()
  if mode == .strict then
    for key in ["qir_major_version", "qir_minor_version", "dynamic_qubit_management",
                "dynamic_result_management"] do
      unless seen.contains key do throw s!"missing module flag {key}"

end Reader
end LLVQM.QIR
