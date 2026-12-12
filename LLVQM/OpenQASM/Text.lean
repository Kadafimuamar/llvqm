import LLVQM.OpenQASM.Basic
import LLVQM.Number

namespace LLVQM.OpenQASM

namespace Reader
open Std.Internal.Parsec Std.Internal.Parsec.String

private def comment : Parser Unit :=
  (skipString "//" *> discard (manyChars (satisfy (· != '\n')))) <|> do
    skipString "/*"
    discard (many (notFollowedBy (skipString "*/") *> any))
    skipString "*/"

private def space : Parser Unit := ws *> discard (many (comment <* ws))
private def token (s : String) := skipString s <* space
private def wordChar (c : Char) := c.isAlphanum || c == '_'

private def keyword (s : String) : Parser Unit :=
  attempt (skipString s <* notFollowedBy (satisfy wordChar)) <* space

private def ident : Parser String := do
  let c ← satisfy (fun c => c.isAlpha || c == '_') <|> fail "expected an identifier"
  let rest ← manyChars (satisfy wordChar)
  space
  return String.singleton c ++ rest

private def commaList (p : Parser α) : Parser (List α) := do
  let a ← p
  return a :: (← many (token "," *> p)).toList

private def designator := token "[" *> digits <* space <* token "]"
private def ref : Parser Ref := return ⟨← ident, ← optional designator⟩

private def negate : Number.Literal → Number.Literal
  | .integer n => .integer (-n)
  | .floating x => .floating (-x)

private def binary (op : Char) (lhs rhs : Number.Literal) : Parser Number.Literal := do
  match lhs, rhs with
  | .integer a, .integer b =>
    if op == '/' && b == 0 then fail "division by zero in angle"
    -- Match Qiskit's floor division for signed integer constants.
    return .integer (match op with
      | '+' => a + b | '-' => a - b | '*' => a * b | _ => a.fdiv b)
  | _, _ =>
    let a ← lhs.finiteFloat
    let b ← rhs.finiteFloat
    if op == '/' && b == 0 then fail "division by zero in angle"
    let x := match op with
      | '+' => a + b | '-' => a - b | '*' => a * b | _ => a / b
    unless x.isFinite do fail "non-finite angle"
    return .floating x

private partial def expression (atom : Parser α) (neg : α → α)
    (combine : Char → α → α → Parser α) (prec : Nat := 0) : Parser α := do
  let mut lhs ←
    (token "(" *> expression atom neg combine 0 <* token ")") <|>
    (token "-" *> (neg <$> expression atom neg combine 3)) <|>
    (token "+" *> expression atom neg combine 3) <|> atom
  repeat
    let some c ← peek? | break
    let priority := if c == '+' || c == '-' then 1 else if c == '*' || c == '/' then 2 else 0
    if priority ≤ prec then break
    skip
    space
    let rhs ← expression atom neg combine priority
    lhs ← combine c lhs rhs
  return lhs

private def scalar (pi tau : α) (num : Parser α) : Parser α :=
  ((keyword "pi" <|> token "π") *> pure pi) <|>
  ((keyword "tau" <|> token "τ") *> pure tau) <|> (num <* space)

private def angle : Parser Float :=
  expression (scalar (.floating 3.141592653589793) (.floating 6.283185307179586) Number.literal)
    negate binary >>= Number.Literal.finiteFloat

/-- Exact import interprets written decimals rationally and keeps π formal. -/
private structure ExactAngle where
  rad : Rat
  pi : Rat := 0
  integer : Bool := false
  deriving Inhabited

private def ExactAngle.negate (a : ExactAngle) : ExactAngle :=
  { a with rad := -a.rad, pi := -a.pi }

private def ExactAngle.combine (op : Char) (a b : ExactAngle) : Parser ExactAngle := do
  let integer := a.integer && b.integer
  match op with
  | '+' => return ⟨a.rad + b.rad, a.pi + b.pi, integer⟩
  | '-' => return ⟨a.rad - b.rad, a.pi - b.pi, integer⟩
  | '*' =>
    if a.pi != 0 && b.pi != 0 then fail "angle contains a product of pi terms"
    return ⟨a.rad * b.rad, a.pi * b.rad + b.pi * a.rad, integer⟩
  | _ =>
    if b.pi != 0 then fail "division by a pi expression is unsupported in exact angles"
    if b.rad == 0 then fail "division by zero in angle"
    let quotient := a.rad / b.rad
    return if integer then ⟨quotient.floor, 0, true⟩ else ⟨quotient, a.pi / b.rad, false⟩

private def exactAngle : Parser IR.Angle := do
  let numeric := (fun (rad, integer) => { rad, integer : ExactAngle }) <$> Number.exactLiteral
  let a ← expression (scalar ⟨0, 1, false⟩ ⟨0, 2, false⟩ numeric) ExactAngle.negate ExactAngle.combine
  if a.pi == 0 then return [⟨a.rad, ""⟩]
  if a.rad == 0 then return [⟨a.pi, "pi"⟩]
  return [⟨a.rad, ""⟩, ⟨a.pi, "pi"⟩]

private def operands : Parser (List Ref) := do
  if (← peek?) == some ';' then return []
  commaList ref

private def action (readAngle : Parser α) (gate : String → List α → List Ref → Action) :
    Parser Action := do
  let name ← ident
  let act ← match name with
    | "barrier" => Action.barrier <$> operands
    | "reset" => Action.reset <$> ref
    | _ => do
      let args ← optional (token "(" *> commaList readAngle <* token ")")
      pure (gate name (args.getD []) (← operands))
  token ";"
  return act

private def arm (action : Parser Action) : Parser (List Action) :=
  (token "{" *> (Array.toList <$> many action) <* token "}") <|> (List.singleton <$> action)

private def branch (action : Parser Action) : Parser Statement := do
  token "("
  let negated := (← optional (token "!")).isSome
  let bit ← ref
  let mut positive := !negated
  if let some neq ← optional ((token "==" *> pure false) <|> (token "!=" *> pure true)) then
    let value ← ((token "1" <|> keyword "true") *> pure true) <|>
                 ((token "0" <|> keyword "false") *> pure false)
    positive := positive == (value != neq)
  token ")"
  let yes ← arm action
  let no := (← optional (keyword "else" *> arm action)).getD []
  return if positive then .branch bit yes no else .branch bit no yes

private def declaration (kind : Kind) (legacy := false) : Parser Statement := do
  let size ← if legacy then pure none else optional designator
  let name ← ident
  let n ← if legacy then optional designator else pure size
  let initial ← optional (token "=" *> keyword "measure" *> ref)
  token ";"
  return .declare kind name n initial

/-- A pragma consumes its entire physical line. Never parse a suffix as code. -/
private def pragmaLine : Parser Statement := do
  attempt (skipString "pragma" <* notFollowedBy (satisfy wordChar))
  let payload ← manyChars (satisfy fun c => c != '\n' && c != '\r')
  let parts := (payload.splitToList (fun c => c == ' ' || c == '\t')).filter (!·.isEmpty)
  unless parts == ["llvqm", "no_outputs"] do fail "unsupported pragma payload"
  space
  return .noOutputs

private def statement (action : Parser Action) : Parser Statement :=
  (keyword "qubit" *> declaration .qubit) <|>
  (keyword "bit" *> declaration .bit) <|>
  (keyword "qreg" *> declaration .qubit true) <|>
  (keyword "creg" *> declaration .bit true) <|>
  (keyword "output" *> keyword "bit" *> declaration .output) <|>
  (keyword "if" *> branch action) <|>
  pragmaLine <|>
  (do
    keyword "measure"
    let src ← ref
    let dest ← optional (token "->" *> ref)
    token ";"
    return .measure src dest) <|>
  (do
    let dest ← attempt (ref <* token "=")
    let measuring ← optional (keyword "measure")
    let src ← ref
    token ";"
    return if measuring.isSome then .measure src (some dest) else .copyOut dest src) <|>
  (Statement.action <$> action)

private def programWith (action : Parser Action) : Parser Program := do
  space
  if (← optional (keyword "OPENQASM")).isSome then
    let version ← manyChars (satisfy fun c => c.isDigit || c == '.')
    unless ["3", "3.0", "3.1"].contains version do fail s!"unsupported OpenQASM version '{version}'"
    space
    token ";"
  if (← optional (keyword "include")).isSome then
    token "\"stdgates.inc\""
    token ";"
  let stmts ← many (statement action)
  eof
  return ⟨stmts.toList⟩

def program : Parser Program := programWith (action angle .gate)

end Reader

def parse (source : String) : Except String Program := Reader.program.run source

def readExactIR (source : String) : Except String IR.Module :=
  (Reader.programWith (Reader.action Reader.exactAngle .exactGate)).run source >>= Program.toExactIR

def Ref.render (r : Ref) : String :=
  match r.index with
  | none => r.name
  | some i => s!"{r.name}[{i}]"

private def operandText (refs : List Ref) : String :=
  if refs.isEmpty then "" else " " ++ String.intercalate ", " (refs.map Ref.render)

private def exactAngleText (angle : IR.Angle) : String :=
  String.intercalate "+" (angle.map fun term =>
    if term.symbol.isEmpty && term.factor.den != 1 then
      s!"{term.factor.num}.0/{term.factor.den}"
    else term.render)

def Action.render : Action → String
  | .gate name args qs =>
    let angles := if args.isEmpty then "" else "(" ++ String.intercalate ", " (args.map Number.render) ++ ")"
    name ++ angles ++ operandText qs ++ ";"
  | .exactGate name args qs =>
    let angles := if args.isEmpty then "" else "(" ++ String.intercalate ", " (args.map exactAngleText) ++ ")"
    name ++ angles ++ operandText qs ++ ";"
  | .reset q => "reset " ++ q.render ++ ";"
  | .barrier qs => "barrier" ++ operandText qs ++ ";"

private def block (acts : List Action) : String :=
  "{\n" ++ String.join (acts.map fun act => "  " ++ act.render ++ "\n") ++ "}"

def Statement.render : Statement → String
  | .declare k name size initial =>
    let ty := match k with | .qubit => "qubit" | .bit => "bit" | .output => "output bit"
    let init := (initial.map (fun q => " = measure " ++ q.render)).getD ""
    ty ++ (size.map (fun n => s!"[{n}]")).getD "" ++ " " ++ name ++ init ++ ";"
  | .action op => op.render
  | .measure q dest => (dest.map (fun r => r.render ++ " = ")).getD "" ++ "measure " ++ q.render ++ ";"
  | .branch r yes no =>
    s!"if ({r.render}) " ++ block yes ++ (if no.isEmpty then "" else " else " ++ block no)
  | .copyOut dest src => dest.render ++ " = " ++ src.render ++ ";"
  | .noOutputs => "pragma llvqm no_outputs"

def Program.render (p : Program) : String :=
  "OPENQASM 3.0;\ninclude \"stdgates.inc\";\n" ++
    String.join (p.statements.map fun stmt => stmt.render ++ "\n")

end LLVQM.OpenQASM
