import LLVQM.OpenQASM.Static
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

private def outputIdent : Parser String := do
  let name ← ident
  unless isOutputIdentifier name do fail s!"invalid OpenQASM public output name '{name}'"
  return name

private def commaList (p : Parser α) : Parser (List α) := do
  let a ← p
  return a :: (← many (token "," *> p)).toList

private def gateArguments (p : Parser α) : Parser (List α) := do
  let args ← optional (token "(" *> optional (commaList p) <* token ")")
  return args.join.getD []

private def designator := token "[" *> digits <* space <* token "]"
private def ref : Parser Ref := return ⟨← ident, ← optional designator⟩

private def negate : Number.Literal → Number.Literal
  | .integer n => .integer (-n)
  | .floating x => .floating (-x)

private def binary (op : Char) (lhs rhs : Number.Literal) : Parser Number.Literal :=
  match lhs.combine op rhs with
  | .ok value => pure value
  | .error message => fail message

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

private def scalarLiteral : Parser Static.Scalar :=
  scalar ⟨0, 1, false, none⟩ ⟨0, 2, false, none⟩ do
    let (rad, integer) ← Number.exactLiteral
    return { rad, integer }

private def exactAngle : Parser IR.Angle := do
  let a ← expression scalarLiteral Static.Scalar.negate fun op a b =>
    match Static.Scalar.combine op a b with
    | .ok value => pure value
    | .error msg => fail msg
  return IR.Angle.closed a.rad a.pi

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
      pure (gate name (← gateArguments readAngle) (← operands))
  token ";"
  return act

private def arm (action : Parser Action) : Parser (List Action) :=
  (token "{" *> (Array.toList <$> many action) <* token "}") <|> (List.singleton <$> action)

private def branchWith (readBit : Parser β) (readArm : Parser (List α)) :
    Parser (β × List α × List α) := do
  token "("
  let negated := (← optional (token "!")).isSome
  let bit ← readBit
  let mut positive := !negated
  if let some neq ← optional ((token "==" *> pure false) <|> (token "!=" *> pure true)) then
    let value ← ((token "1" <|> keyword "true") *> pure true) <|>
                 ((token "0" <|> keyword "false") *> pure false)
    positive := positive == (value != neq)
  token ")"
  let yes ← readArm
  let no := (← optional (keyword "else" *> readArm)).getD []
  return if positive then (bit, yes, no) else (bit, no, yes)

private def branch (action : Parser Action) : Parser Statement := do
  let (bit, yes, no) ← branchWith ref (arm action)
  return .branch bit yes no

private def declaration (kind : Kind) (legacy := false) : Parser Statement := do
  let size ← if legacy then pure none else optional designator
  let name ← if kind == .output then outputIdent else ident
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

private def nonGateStatement (action : Parser Action) : Parser Statement :=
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
    return if measuring.isSome then .measure src (some dest) else .copyOut dest src)

private def prologue : Parser Bool := do
  space
  if (← optional (keyword "OPENQASM")).isSome then
    let version ← manyChars (satisfy fun c => c.isDigit || c == '.')
    unless ["3", "3.0", "3.1"].contains version do fail s!"unsupported OpenQASM version '{version}'"
    space
    token ";"
  if (← optional (keyword "include")).isSome then
    token "\"stdgates.inc\""
    token ";"
    return true
  return false

private def programWith (action : Parser Action) : Parser Program := do
  discard prologue
  let stmts ← many (nonGateStatement action <|> (Statement.action <$> action))
  eof
  return ⟨stmts.toList⟩

def program : Parser Program := programWith (action angle .gate)

private def staticExpr : Parser Static.Expr :=
  expression ((Static.Expr.literal <$> scalarLiteral) <|> (Static.Expr.variable <$> ident))
    .negate (fun op a b => pure (.binary op a b))

private def staticOperand : Parser Static.Operand :=
  return ⟨← ident, ← optional (token "[" *> staticExpr <* token "]")⟩

private def staticDeclaration (kind : Kind) : Parser Static.Node := do
  let width ← optional (token "[" *> staticExpr <* token "]")
  let name ← if kind == .output then outputIdent else ident
  let initial ← optional (token "=" *> keyword "measure" *> staticOperand)
  token ";"
  return .declare kind name width initial

private def staticModifier : Parser Static.Modifier := do
  let parens := token "(" *> staticExpr <* token ")"
  let m ← (keyword "inv" *> pure .inv) <|> (keyword "pow" *> (Static.Modifier.pow <$> parens)) <|> do
    let negative ← (keyword "negctrl" *> pure true) <|> (keyword "ctrl" *> pure false)
    let count ← optional parens
    return .ctrl negative (count.getD (.literal ⟨1, 0, true, none⟩))
  token "@"
  return m

private def integerType : Parser (Bool × Option Nat) := do
  let unsigned ← (keyword "uint" *> pure true) <|> (keyword "int" *> pure false)
  return (unsigned, ← optional designator)

private def staticIndices : Parser Static.Indices :=
  (Static.Indices.set <$> (token "{" *> commaList staticExpr <* token "}")) <|> do
    token "["
    let start ← staticExpr
    token ":"
    let middle ← staticExpr
    let stop ← optional (token ":" *> staticExpr)
    token "]"
    return if let some stop := stop then .range start (some middle) stop else .range start none middle

private partial def staticNode : Parser Static.Node := do
  let block := token "{" *> (Array.toList <$> many staticNode) <* token "}"
  let readAction := action exactAngle .exactGate
  (keyword "qubit" *> staticDeclaration .qubit) <|>
  (keyword "bit" *> staticDeclaration .bit) <|>
  (keyword "output" *> keyword "bit" *> staticDeclaration .output) <|>
  (do
    keyword "measure"
    let src ← staticOperand
    let dest ← optional (token "->" *> staticOperand)
    token ";"
    return .measure src dest) <|>
  (do
    let dest ← attempt (staticOperand <* token "=")
    let measuring ← optional (keyword "measure")
    let src ← staticOperand
    token ";"
    return if measuring.isSome then .measure src (some dest) else .copy dest src) <|>
  (do
    keyword "if"
    let (bit, yes, no) ← branchWith staticOperand (block <|> (List.singleton <$> staticNode))
    return .branch bit yes no) <|>
  (do
    keyword "reset"
    let target ← staticOperand
    token ";"
    return .reset target) <|>
  (do
    keyword "barrier"
    let targets ← if (← peek?) == some ';' then pure [] else commaList staticOperand
    token ";"
    return .barrier targets) <|>
  (Static.Node.plain <$> nonGateStatement readAction) <|>
  (do
    keyword "gate"
    let name ← ident
    let params ← optional (token "(" *> optional (commaList ident) <* token ")")
    let wires ← commaList ident
    return .define name (params.join.getD []) wires (← block)) <|>
  (do
    keyword "for"
    let (unsigned, width) ← integerType
    let name ← ident
    keyword "in"
    let indices ← staticIndices
    let body ← block <|> (List.singleton <$> staticNode)
    return .loop name unsigned width indices body) <|>
  (do
    keyword "const"
    let (unsigned, width) ← integerType
    let name ← ident
    token "="
    let value ← staticExpr
    token ";"
    return .constant name unsigned width value) <|>
  (do
    let mods ← many staticModifier
    let name ← ident
    let args ← gateArguments staticExpr
    let wires ← if (← peek?) == some ';' then pure [] else commaList staticOperand
    token ";"
    return .apply mods.toList name args wires)

private def staticProgram : Parser (Bool × List Static.Node) := do
  let stdgates ← prologue
  let nodes ← many staticNode
  eof
  return (stdgates, nodes.toList)

end Reader

def parse (source : String) : Except String Program := Reader.program.run source

private def elaboratedProgram (source : String) (binary : Bool) : Except String Program := do
  let (stdgates, nodes) ← Reader.staticProgram.run source
  Static.elaborate nodes stdgates binary

private def exactProgram (source : String) : Except String Program := do
  match (Reader.programWith (Reader.action Reader.exactAngle .exactGate)).run source with
  | .ok p => return p
  | .error _ => elaboratedProgram source false

def readExactIR (source : String) : Except String IR.Module := exactProgram source >>= Program.toExactIR

private def numericalIR (m : IR.Module) : Except String IR.Module := do
  let c := (← m.lower).circuit
  let code := c.code.filterMap fun
    | .op (.gate g args qs) => some (IR.Call.ofMachine g args qs)
    | _ => none
  { m.program with code }.validate

def readBinaryIR (source : String) : Except String IR.Module := do
  match parse source with
  | .ok p => p.toIR
  | .error _ => elaboratedProgram source true >>= Program.toExactIR >>= numericalIR

def readCheckedIR (source : String) (binary := false) : Except String IR.Dynamic.CheckedInput := do
  if !binary then return ← (← exactProgram source).toCheckedIR true
  match parse source with
  | .ok p => p.toCheckedIR false
  | .error _ =>
    match ← (← elaboratedProgram source true).toCheckedIR true with
    | .static m => return .static (← numericalIR m)
    | .dynamic m =>
      let registers := m.program.outputs.map fun r => (r.name, r.width)
      return .dynamic (← IR.Dynamic.fromMachine (← m.lower) registers)

def Ref.render (r : Ref) : String :=
  match r.index with
  | none => r.name
  | some i => s!"{r.name}[{i}]"

private def operandText (refs : List Ref) : String :=
  if refs.isEmpty then "" else " " ++ String.intercalate ", " (refs.map Ref.render)

private def exactAngleText (angle : IR.Angle) : String :=
  String.intercalate "+" (angle.map fun term =>
    if term.symbol.isEmpty && term.factor.den != 1 then
      match Number.terminatingDecimal term.factor with
      | some literal => literal
      | none => s!"{term.factor.num}.0/{term.factor.den}"
    else term.render)

private def Action.renderWith (rename : String → String) : Action → String
  | .gate name args qs =>
    let angles := if args.isEmpty then "" else "(" ++ String.intercalate ", " (args.map Number.render) ++ ")"
    rename name ++ angles ++ operandText qs ++ ";"
  | .exactGate name args qs =>
    let angles := if args.isEmpty then "" else "(" ++ String.intercalate ", " (args.map exactAngleText) ++ ")"
    rename name ++ angles ++ operandText qs ++ ";"
  | .reset q => "reset " ++ q.render ++ ";"
  | .barrier qs => "barrier" ++ operandText qs ++ ";"

def Action.render : Action → String := Action.renderWith id

private def block (acts : List Action) (rename : String → String) : String :=
  "{\n" ++ String.join (acts.map fun act => "  " ++ act.renderWith rename ++ "\n") ++ "}"

private def Statement.renderWith (rename : String → String) : Statement → String
  | .declare k name size initial =>
    let ty := match k with | .qubit => "qubit" | .bit => "bit" | .output => "output bit"
    let init := (initial.map (fun q => " = measure " ++ q.render)).getD ""
    ty ++ (size.map (fun n => s!"[{n}]")).getD "" ++ " " ++ name ++ init ++ ";"
  | .action op => op.renderWith rename
  | .measure q dest => (dest.map (fun r => r.render ++ " = ")).getD "" ++ "measure " ++ q.render ++ ";"
  | .branch r yes no =>
    s!"if ({r.render}) " ++ block yes rename ++
      (if no.isEmpty then "" else " else " ++ block no rename)
  | .copyOut dest src => dest.render ++ " = " ++ src.render ++ ";"
  | .noOutputs => "pragma llvqm no_outputs"

def Statement.render : Statement → String := Statement.renderWith id

private def gateDependencies : Gate → List Gate
  | .cx | .ccx => [.x]
  | .cy => [.y] | .cz => [.z] | .ch => [.h]
  | .crx => [.rx] | .cry => [.ry] | .crz => [.rz] | .cp => [.p]
  | .swap => [.cx] | .cswap => [.swap]
  | _ => []

/-- Gate definitions for programs whose public names collide with stdgates.inc.
    OpenQASM 3.0 U carries a phase of θ/2 relative to LLQ U. -/
private def standaloneBody (name : Gate → String) : Gate → String
  | .id => "U(0,0,0) a;"
  | .x => "gphase(-pi/2); U(pi,0,pi) a;"
  | .y => "gphase(-pi/2); U(pi,pi/2,pi/2) a;"
  | .z => "U(0,0,pi) a;"
  | .h => "gphase(-pi/4); U(pi/2,0,pi) a;"
  | .s => "U(0,0,pi/2) a;" | .sdg => "U(0,0,-pi/2) a;"
  | .t => "U(0,0,pi/4) a;" | .tdg => "U(0,0,-pi/4) a;"
  | .sx => "U(pi/2,-pi/2,pi/2) a;"
  | .rx => "gphase(-theta/2); U(theta,-pi/2,pi/2) a;"
  | .ry => "gphase(-theta/2); U(theta,0,0) a;"
  | .rz => "gphase(-theta/2); U(0,0,theta) a;"
  | .p => "U(0,0,theta) a;"
  | .u3 => "gphase(-theta-phi/2-lambda/2); U(theta,phi,lambda) a;"
  | .cx => s!"ctrl @ {name .x} a,b;"
  | .cy => s!"ctrl @ {name .y} a,b;"
  | .cz => s!"ctrl @ {name .z} a,b;"
  | .ch => s!"ctrl @ {name .h} a,b;"
  | .crx => s!"ctrl @ {name .rx}(theta) a,b;"
  | .cry => s!"ctrl @ {name .ry}(theta) a,b;"
  | .crz => s!"ctrl @ {name .rz}(theta) a,b;"
  | .cp => s!"ctrl @ {name .p}(theta) a,b;"
  | .cu => "ctrl @ gphase(gamma-theta/2) a; ctrl @ U(theta,phi,lambda) a,b;"
  | .swap => s!"{name .cx} a,b; {name .cx} b,a; {name .cx} a,b;"
  | .ccx => s!"ctrl(2) @ {name .x} a,b,c;"
  | .cswap => s!"ctrl @ {name .swap} a,b,c;"
  | .u | .gphase => ""

private def Action.gateName : Action → Option String
  | .gate name .. | .exactGate name .. => some name
  | _ => none

private def standaloneNames (p : Program) : Std.TreeMap String String := Id.run do
  let declared := p.statements.filterMap fun
    | .declare _ name .. => some name
    | _ => none
  let called := p.statements.flatMap fun
    | .action act => act.gateName.toList
    | .branch _ yes no => (yes ++ no).filterMap Action.gateName
    | _ => []
  let mut needed := Std.TreeSet.ofList called
  -- Dependencies precede their dependents in Gate.all.
  for g in Gate.all.reverse do
    if needed.contains g.name then
      for dep in gateDependencies g do
        needed := needed.insert dep.name
  let mut used := Std.TreeSet.ofList declared
  let mut names := {}
  for g in Gate.all do
    if g != .u && g != .gphase && needed.contains g.name then
      let name := freshName used ("llvqm_" ++ g.name)
      names := names.insert g.name name
      used := used.insert name
  return names

def Program.render (p : Program) : String := Id.run do
  let mut prelude := "OPENQASM 3.0;\n"
  let mut names : Std.TreeMap String String := {}
  if p.standardInclude then
    prelude := prelude ++ "include \"stdgates.inc\";\n"
  else
    names := standaloneNames p
    let name := fun (g : Gate) => names[g.name]?.getD g.name
    for g in Gate.all do
      if let some helper := names[g.name]? then
        let angles := ["theta", "phi", "lambda", "gamma"].take g.parameters
        let params := if angles.isEmpty then "" else "(" ++ String.intercalate "," angles ++ ")"
        let wires := String.intercalate "," (["a", "b", "c"].take g.arity)
        prelude := prelude ++ s!"gate {helper}{params} {wires} " ++
          "{ " ++ standaloneBody name g ++ " }\n"
  return prelude ++ String.join (p.statements.map fun stmt =>
    stmt.renderWith (fun name => names[name]?.getD name) ++ "\n")

end LLVQM.OpenQASM

namespace LLVQM.IR

def Module.toOpenQASM (m : Module) (bindings : Bindings := []) : Except String OpenQASM.Program := do
  let p ← m.encodeOpenQASM bindings
  unless p.standardInclude do discard (OpenQASM.readExactIR p.render)
  return p

def Module.toBinaryOpenQASM (m : Module) (bindings : Bindings := []) : Except String OpenQASM.Program := do
  let p ← m.encodeBinaryOpenQASM bindings
  unless p.standardInclude do discard (OpenQASM.readBinaryIR p.render)
  return p

end LLVQM.IR

namespace LLVQM.IR.Dynamic

def Module.toOpenQASM (m : Module) (bindings : Bindings := []) (binary := false) :
    Except String OpenQASM.Program := do
  let p ← m.encodeOpenQASM bindings binary
  unless p.standardInclude do discard (OpenQASM.readCheckedIR p.render binary)
  return p

end LLVQM.IR.Dynamic
