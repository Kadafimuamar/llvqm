import LLVQM.IR
import Lean.Data.Json

namespace LLVQM.IR

structure AngleEquality where
  lhs : Angle
  rhs : Angle
  deriving Repr, DecidableEq

/-- A directed rewrite of a contiguous gate window. `Call.wires` index the
    local wire declarations, and `angles` declare exact affine metavariables. -/
structure Rule where
  name : String
  wires : List String
  angles : List String := []
  requires : List Feature := []
  angleEqualities : List AngleEquality := []
  lhs : List Call
  rhs : List Call
  deriving Repr, DecidableEq

namespace Rule

def schemaVersion : Nat := 1

private def checkAngle (r : Rule) (a : Angle) : Except String Unit := do
  if a.isEmpty then throw "empty angle expression"
  for piece in a do
    unless piece.symbol == "" || piece.symbol == "pi" || r.angles.contains piece.symbol do
      throw s!"undeclared angle '{piece.symbol}'"

private def checkCall (r : Rule) (c : Call) : Except String Unit := do
  let name := c.gate.name
  unless c.args.length == c.gate.parameters && c.wires.length == c.gate.arity do
    throw s!"wrong number of angles or wires for {name}"
  unless decide c.wires.Nodup do throw s!"repeated operand for {name}"
  for wire in c.wires do
    unless wire < r.wires.length do throw s!"undeclared wire index {wire} for {name}"
  for arg in c.args do r.checkAngle arg
  for feature in c.needs do
    unless r.requires.contains feature do
      throw s!"missing coefficient requirement '{feature.name}' for {name}"

/-- Structural checks shared by Lean constructors and the JSON decoder. -/
def check (r : Rule) : Except String Unit := do
  unless !r.name.isEmpty && r.name.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') do
    throw "invalid rule name"
  if r.lhs.isEmpty then throw "the left-hand side must contain at least one gate"
  let names := r.wires ++ r.angles
  unless decide names.Nodup do throw "duplicate wire or angle declaration"
  for name in names do
    unless ident name && !["pi", "π", "h", "neg", "star"].contains name do
      throw s!"invalid wire or angle name '{name}'"
  unless decide r.requires.Nodup do throw "duplicate coefficient requirement"
  for c in r.lhs ++ r.rhs do r.checkCall c
  for i in List.range r.wires.length do
    unless r.lhs.any (fun c => c.wires.contains i) do
      throw s!"wire '{r.wires[i]?.getD ""}' is absent from the left-hand side"
  for name in r.angles do
    unless r.lhs.any (fun c => c.args.contains [⟨1, name⟩]) do
      throw s!"angle '{name}' needs a bare capture on the left-hand side"
  for equality in r.angleEqualities do
    r.checkAngle equality.lhs
    r.checkAngle equality.rhs

/-- A shape-checked rule candidate. -/
structure Checked where
  rule : Rule
  valid : rule.check = .ok ()

def validate (r : Rule) : Except String Checked :=
  match h : r.check with
  | .ok _ => .ok ⟨r, h⟩
  | .error message => .error message

/-- Wire positions map injectively into the circuit, with no adjacency assumption. -/
def WiresFit (r : Rule) (width : Nat) (wire : Nat → Nat) : Prop :=
  ((List.range r.wires.length).map wire).Nodup ∧ ∀ i < r.wires.length, wire i < width

/-- Substitute in one step, since a circuit angle can reuse a rule variable's name. -/
def substituteAngle (r : Rule) (angle : String → Angle) (a : Angle) : Angle :=
  a.flatMap fun piece =>
    if r.angles.contains piece.symbol then
      (angle piece.symbol).map fun term => { term with factor := piece.factor * term.factor }
    else [piece]

def instantiate (r : Rule) (wire : Nat → Nat) (angle : String → Angle) (code : List Call) : List Call :=
  code.map fun c => { c with args := c.args.map (r.substituteAngle angle), wires := c.wires.map wire }

open Lean

private def checkKeys (json : Json) (keys : List String) : Except String Unit := do
  for (key, _) in (← json.getObj?).toList do
    unless keys.contains key do throw s!"unknown field '{key}' in rule v1"

private def parseAngle (names : List String) (source : String) : Except String Angle := do
  let some angle := angle? names source | throw s!"invalid rule angle '{source}'"
  return angle

private def parseCall (wires angles : List String) (json : Json) : Except String Call := do
  checkKeys json ["gate", "angles", "wires"]
  let name ← json.getObjValAs? String "gate"
  let some gate := Gate.all.find? (·.name == name) | throw s!"unknown gate '{name}'"
  let args ← (← json.getObjValAs? (List String) "angles").mapM (parseAngle angles)
  let indices ← (← json.getObjValAs? (List String) "wires").mapM fun wire => do
    unless wires.contains wire do throw s!"undeclared wire '{wire}'"
    return wires.idxOf wire
  return ⟨gate, args, indices⟩

private def parseEquality (angles : List String) (json : Json) : Except String AngleEquality := do
  checkKeys json ["lhs", "rhs"]
  return ⟨← parseAngle angles (← json.getObjValAs? String "lhs"),
    ← parseAngle angles (← json.getObjValAs? String "rhs")⟩

def decode (json : Json) : Except String Checked := do
  let version ← json.getObjValAs? Nat "schema_version"
  unless version == schemaVersion do throw s!"unsupported rule schema version {version}"
  checkKeys json ["schema_version", "name", "wires", "angles", "requires", "angle_equalities", "lhs", "rhs"]
  let name ← json.getObjValAs? String "name"
  let wires ← json.getObjValAs? (List String) "wires"
  let angles ← json.getObjValAs? (List String) "angles"
  let requires ← (← json.getObjValAs? (List String) "requires").mapM fun f => do
    let some feature := feature? f | throw s!"unknown coefficient requirement '{f}'"
    return feature
  let equalities ← (← json.getObjValAs? (List Json) "angle_equalities").mapM (parseEquality angles)
  let lhs ← (← json.getObjValAs? (List Json) "lhs").mapM (parseCall wires angles)
  let rhs ← (← json.getObjValAs? (List Json) "rhs").mapM (parseCall wires angles)
  (Rule.mk name wires angles requires equalities lhs rhs).validate

def parse (source : String) : Except String Checked := Json.parse source >>= decode

private def encodeCall (wires : List String) (c : Call) : Json :=
  Json.mkObj [("gate", toJson c.gate.name), ("angles", toJson (c.args.map Angle.render)),
    ("wires", toJson (c.wires.map (fun i => wires[i]?.getD "")))]

private def encodeEquality (e : AngleEquality) : Json :=
  Json.mkObj [("lhs", toJson e.lhs.render), ("rhs", toJson e.rhs.render)]

def Checked.toJson (checked : Checked) : Json :=
  let r := checked.rule
  Json.mkObj [("schema_version", Lean.toJson schemaVersion), ("name", Lean.toJson r.name),
    ("wires", Lean.toJson r.wires), ("angles", Lean.toJson r.angles),
    ("requires", Lean.toJson (r.requires.map Feature.name)),
    ("angle_equalities", Lean.toJson (r.angleEqualities.map encodeEquality)),
    ("lhs", Lean.toJson (r.lhs.map (encodeCall r.wires))),
    ("rhs", Lean.toJson (r.rhs.map (encodeCall r.wires)))]

def Checked.render (checked : Checked) : String := checked.toJson.pretty ++ "\n"

end Rule
end LLVQM.IR
