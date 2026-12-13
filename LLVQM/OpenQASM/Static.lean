import LLVQM.OpenQASM.Basic
import LLVQM.Number

/-! Compile-time elaboration of OpenQASM's static gate language. Angles use
exact arithmetic or the binary64 rules selected by the reader. -/
namespace LLVQM.OpenQASM.Static

structure IntegerType where
  unsigned : Bool
  width : Option Nat
  deriving BEq

structure Scalar where
  rad : Rat
  pi : Rat := 0
  integer : Bool := false
  intType : Option IntegerType := none
  deriving Inhabited

def Scalar.negate (a : Scalar) : Scalar := { a with rad := -a.rad, pi := -a.pi }

private def IntegerType.fitsWidth (t : IntegerType) (value : Int) (bits : Nat) : Bool :=
  let magnitude := if value < 0 then (-value - 1).toNat else value.toNat
  magnitude == 0 || magnitude.log2 < bits - (if t.unsigned then 0 else 1)

private def IntegerType.check (t : IntegerType) (value : Int) : Except String Unit := do
  if t.unsigned && value < 0 then throw "negative uint value"
  if let some bits := t.width then
    if bits == 0 then throw "integer width must be positive"
    unless t.fitsWidth value bits do throw "compile-time integer does not fit its declared width"

private def IntegerType.scalar (t : IntegerType) (value : Int) : Scalar :=
  ⟨value, 0, true, some t⟩

private def IntegerType.result (t : IntegerType) (value : Int) : Except String Scalar := do
  if t.unsigned then
    if let some bits := t.width then
      if value < 0 || !t.fitsWidth value bits then
        if bits > defaultExpansionLimit then throw "uint wrap exceeds OpenQASM static expansion limit"
        return t.scalar (value % (2 : Int)^bits)
  t.check value
  return t.scalar value

private def IntegerType.promote (a b : Scalar) : Except String (Option IntegerType) := do
  match a.intType, b.intType with
  | none, none => return none
  | some t, none =>
    t.check b.rad.num
    return some t
  | none, some t =>
    t.check a.rad.num
    return some t
  | some x, some y =>
    if x == y then return some x
    if let (some i, some j) := (x.width, y.width) then
      if x.unsigned == y.unsigned then return some { x with width := some (max i j) }
    throw "unsupported promotion between OpenQASM integer types"

private def IntegerType.combine (t : IntegerType) (op : Char) (a b : Int) :
    Except String Scalar := do
  if op == '/' && b == 0 then throw "division by zero in angle"
  t.result (match op with
    | '+' => a + b
    | '-' => a - b
    | '*' => a * b
    | _ => if t.width.isSome then a.tdiv b else a.fdiv b)

def Scalar.combine (op : Char) (a b : Scalar) : Except String Scalar := do
  let integer := a.integer && b.integer
  if integer then
    if let some t ← IntegerType.promote a b then return ← t.combine op a.rad.num b.rad.num
  match op with
  | '+' => return ⟨a.rad + b.rad, a.pi + b.pi, integer, none⟩
  | '-' => return ⟨a.rad - b.rad, a.pi - b.pi, integer, none⟩
  | '*' =>
    if a.pi != 0 && b.pi != 0 then throw "angle contains a product of pi terms"
    return ⟨a.rad * b.rad, a.pi * b.rad + b.pi * a.rad, integer, none⟩
  | _ =>
    if b.pi != 0 then throw "division by a pi expression is unsupported in exact angles"
    if b.rad == 0 then throw "division by zero in angle"
    let quotient := a.rad / b.rad
    return if integer then ⟨quotient.floor, 0, true, none⟩ else ⟨quotient, a.pi / b.rad, false, none⟩

private def Scalar.literal (a : Scalar) : Number.Literal :=
  if a.integer then .integer a.rad.num
  else .floating (IR.binary64 (a.rad + a.pi * IR.dyadic 3.141592653589793))

private def Scalar.fromLiteral : Number.Literal → Scalar
  | .integer n => ⟨n, 0, true, none⟩
  | .floating x => ⟨IR.dyadic x, 0, false, none⟩

private def Scalar.asAngle (a : Scalar) (binary : Bool) : Except String Scalar := do
  if binary then return Scalar.fromLiteral (.floating (← a.literal.checkedFloat))
  return { a with integer := false, intType := none }

abbrev Values := Std.TreeMap String Scalar

inductive Expr where
  | literal (value : Scalar)
  | variable (name : String)
  | negate (value : Expr)
  | binary (op : Char) (lhs rhs : Expr)
  deriving Inhabited

def Expr.eval (values : Values) (binary : Bool := false) : Expr → Except String Scalar
  | .literal a => if binary && !a.integer then a.asAngle true else .ok a
  | .variable name =>
    match values[name]? with
    | some value => .ok value
    | none => .error s!"unknown static value '{name}'"
  | .negate a => do
    let value ← a.eval values binary
    if let some t := value.intType then return ← t.result (-value.rad.num)
    return value.negate
  | .binary op a b => do
    let left ← a.eval values binary
    let right ← b.eval values binary
    if binary && !(left.integer && right.integer) then
      return Scalar.fromLiteral (← left.literal.combine op right.literal)
    Scalar.combine op left right

def Expr.int (values : Values) (e : Expr) : Except String Int := do
  let value ← e.eval values
  unless value.integer && value.rad.den == 1 do throw "expected a compile-time integer"
  return value.rad.num

private def Expr.declaredInt (values : Values) (e : Expr) (t : IntegerType) :
    Except String Scalar := do
  let i ← e.int values
  t.check i
  return t.scalar i

structure Operand where
  name : String
  index : Option Expr := none

inductive Modifier where
  | ctrl (negative : Bool) (count : Expr)
  | inv
  | pow (exponent : Expr)

inductive Indices where
  | range (start : Expr) (step : Option Expr) (stop : Expr)
  | set (indices : List Expr)

inductive Node where
  | plain (stmt : Statement)
  | declare (kind : Kind) (name : String) (width : Option Expr) (initial : Option Operand)
  | measure (src : Operand) (dest : Option Operand)
  | copy (dest src : Operand)
  | reset (target : Operand)
  | barrier (targets : List Operand)
  | apply (mods : List Modifier) (name : String) (angles : List Expr) (operands : List Operand)
  | branch (bit : Operand) (onOne onZero : List Node)
  | define (name : String) (params wires : List String) (body : List Node)
  | loop (name : String) (unsigned : Bool) (width : Option Nat) (indices : Indices) (body : List Node)
  | constant (name : String) (unsigned : Bool) (width : Option Nat) (value : Expr)

private structure Primitive where
  gate : Gate
  angles : List IR.Angle
  wires : List Ref

private abbrev Expand := StateT Nat (Except String)

private def spend (n : Nat) : Expand Unit := do
  let remaining ← get
  if n > remaining then throw "OpenQASM static expansion limit exceeded"
  set (remaining - n)

private def scale (k : Rat) (a : IR.Angle) : IR.Angle :=
  a.map fun term => { term with factor := k * term.factor }

private def pi (k : Rat) : IR.Angle := IR.Angle.closed 0 k

private def unary (g : Gate) (a : IR.Angle) (qs : List Ref) : Primitive := ⟨g, [a], qs⟩

private def invert (c : Primitive) : List Primitive :=
  match c.gate, c.angles with
  | .s, _ => [{c with gate := .sdg}]
  | .sdg, _ => [{c with gate := .s}]
  | .t, _ => [{c with gate := .tdg}]
  | .tdg, _ => [{c with gate := .t}]
  | .sx, _ => [unary .rx (pi (-1/2)) c.wires, unary .gphase (pi (-1/4)) []]
  | .u, [theta, phi, lam] => [{c with angles := [scale (-1) theta, scale (-1) lam, scale (-1) phi]}]
  | .cu, [theta, phi, lam, gamma] =>
    [{c with angles := [scale (-1) theta, scale (-1) lam, scale (-1) phi, scale (-1) gamma]}]
  | _, _ => [{c with angles := c.angles.map (scale (-1))}]

/-- Apply a phase to the all-ones assignment. On three or more wires, use
the inclusion-exclusion expansion of AND into XOR parities. -/
private def phaseWhen (wires : List Ref) (angle : IR.Angle) : Expand (List Primitive) := do
  if angle.all (·.factor == 0) then return []
  match wires with
  | [] => spend 1; return [unary .gphase angle []]
  | [_] => spend 1; return [unary .p angle wires]
  | [_, _] => spend 1; return [unary .cp angle wires]
  | _ =>
    let n := wires.length
    let remaining ← get
    if n > (remaining + 1).log2 then throw "controlled phase exceeds OpenQASM static expansion limit"
    let bound := 2 ^ n
    let denominator : Rat := (2 : Rat) ^ (n - 1)
    let mut ops := #[]
    for mask in [1:bound] do
      let subset := (wires.zipIdx.filter (fun (_, i) => mask.testBit i)).map Prod.fst
      let target := subset.getLast!
      let parity := subset.dropLast.map fun q => Primitive.mk .cx [] [q, target]
      let sign : Rat := if subset.length % 2 == 1 then 1 else -1
      spend (2 * parity.length + 1)
      ops := ops ++ (parity ++ [unary .p (scale (sign / denominator) angle) [target]] ++ parity.reverse).toArray
    return ops.toList

private def rotation (axis : Gate) (controls : List Ref) (target : Ref) (angle : IR.Angle) :
    Expand (List Primitive) := do
  if controls.length == 1 then
    spend 1
    return [unary (if axis == .rx then .crx else if axis == .ry then .cry else .crz) angle
      (controls ++ [target])]
  let offset ← phaseWhen controls (scale (-1/2) angle)
  let phase ← phaseWhen (controls ++ [target]) angle
  -- Conjugate Rz by H for X and by S H for Y.
  let h : Primitive := ⟨.h, [], [target]⟩
  let (before, after) := if axis == .rz then ([], []) else if axis == .rx then ([h], [h])
    else ([⟨.sdg, [], [target]⟩, h], [h, ⟨.s, [], [target]⟩])
  spend (before.length + after.length)
  return before ++ offset ++ phase ++ after

private def flip (controls : List Ref) (target : Ref) : Expand (List Primitive) := do
  match controls with
  | [_] => spend 1; return [⟨.cx, [], controls ++ [target]⟩]
  | [_, _] => spend 1; return [⟨.ccx, [], controls ++ [target]⟩]
  | _ =>
    let phase ← phaseWhen controls (pi (1/2))
    return phase ++ (← rotation .rx controls target (pi 1))

private def control (outer : List Ref) (c : Primitive) : Expand (List Primitive) := do
  let target := c.wires.getLast?.getD ⟨"", none⟩
  let controls := outer ++ c.wires.dropLast
  let arg := c.angles.headD []
  match c.gate with
  | .gphase => phaseWhen outer arg
  | .id => return []
  | .x | .cx | .ccx => flip controls target
  | .z | .cz => phaseWhen (outer ++ c.wires) (pi 1)
  | .p | .cp => phaseWhen (outer ++ c.wires) arg
  | .s => phaseWhen (outer ++ c.wires) (pi (1/2))
  | .sdg => phaseWhen (outer ++ c.wires) (pi (-1/2))
  | .t => phaseWhen (outer ++ c.wires) (pi (1/4))
  | .tdg => phaseWhen (outer ++ c.wires) (pi (-1/4))
  | .rx | .crx => rotation .rx controls target arg
  | .ry | .cry => rotation .ry controls target arg
  | .rz | .crz => rotation .rz controls target arg
  | .sx | .y | .cy =>
    let phase ← phaseWhen controls (pi (if c.gate == .sx then 1/4 else 1/2))
    let rot ← rotation (if c.gate == .sx then .rx else .ry) controls target
      (pi (if c.gate == .sx then 1/2 else 1))
    return phase ++ rot
  | .h | .ch =>
    if controls.length == 1 then
      spend 1
      return [⟨.ch, [], controls ++ [target]⟩]
    let z ← phaseWhen (controls ++ [target]) (pi 1)
    return z ++ (← rotation .ry controls target (pi (1/2)))
  | .swap | .cswap =>
    if c.gate == .swap && outer.length == 1 then
      spend 1
      return [⟨.cswap, [], outer ++ c.wires⟩]
    let pair := c.wires.reverse
    let other := pair[1]!
    let shared := outer ++ c.wires.dropLast.dropLast
    let ab ← flip (shared ++ [other]) target
    let ba ← flip (shared ++ [target]) other
    spend ab.length
    return ab ++ ba ++ ab
  | .u | .u3 | .cu =>
    let [theta, phi, lam] := c.angles.take 3 | throw "invalid U gate angles"
    let gamma ← phaseWhen controls (c.angles[3]?.getD [])
    let phaseLam ← phaseWhen (controls ++ [target]) lam
    let ry ← rotation .ry controls target theta
    let phasePhi ← phaseWhen (controls ++ [target]) phi
    return gamma ++ phaseLam ++ ry ++ phasePhi

private def normalize (name : String) (angles : List IR.Angle) (wires : List Ref) :
    Expand (List Primitive) := do
  let (gate, angles) ← resolveGate name angles (pi (1/2))
  unless angles.length == gate.parameters && wires.length == gate.arity do
    throw s!"wrong number of angles or wires for {name}"
  let offsets := match gate, angles with
    | .u, [theta, _, _] => [unary .gphase (scale (1/2) theta) []]
    | .u3, [_, phi, lam] =>
      [unary .gphase (scale (-1/2) phi) [], unary .gphase (scale (-1/2) lam) []]
    | _, _ => if name == "CX" then [unary .p (pi (1/2)) (wires.take 1)] else []
  spend (offsets.length + 1)
  return offsets ++ [⟨if gate == .u3 then .u else gate, angles, wires⟩]

private def Primitive.actions (c : Primitive) : List Action :=
  let emit := fun (g : Gate) as qs => Action.exactGate g.name as qs
  match c.gate, c.angles with
  | .u, [theta, phi, lam] =>
    [emit .p [lam] c.wires, emit .ry [theta] c.wires, emit .p [phi] c.wires]
  | _, _ => [emit c.gate c.angles c.wires]

private structure Definition where
  params : List String
  wires : List String
  body : List Node
  constants : Values
  order : Nat

private structure Scope where
  constants : Values := {}
  wires : Std.TreeMap String (Option Nat) := {}
  gates : Std.TreeMap String Definition := {}
  binary : Bool := false

private structure Frame where
  values : Values
  formals : Option (Std.TreeMap String Ref) := none
  before : Nat

private def Frame.operand (f : Frame) (s : Scope) (o : Operand) : Except String (Ref × Option Nat) := do
  if let some formals := f.formals then
    let some wire := formals[o.name]? | throw s!"unknown gate operand '{o.name}'"
    unless o.index.isNone do throw "cannot index a gate parameter"
    return (wire, none)
  let some width := s.wires[o.name]? | throw s!"unknown quantum operand '{o.name}'"
  let some i := o.index | return (⟨o.name, none⟩, width)
  let index ← i.int f.values
  let some count := width | throw s!"cannot index scalar '{o.name}'"
  unless 0 ≤ index && index.toNat < count do throw s!"index out of bounds for '{o.name}'"
  return (⟨o.name, some index.toNat⟩, none)

private def Operand.address (o : Operand) (values : Values) : Except String Ref := do
  let index ← o.index.mapM fun e => do
    let i ← e.int values
    if i < 0 then throw s!"negative register index for '{o.name}'"
    return i.toNat
  return ⟨o.name, index⟩

private def resetAction (values : Values) (target : Operand) : Expand Action := do
  spend 1
  return .reset (← target.address values)

private def barrierAction (values : Values) (targets : List Operand) : Expand Action := do
  spend (1 + targets.length)
  return .barrier (← targets.mapM (fun target => target.address values))

private def Indices.values (indices : Indices) (env : Values) : Expand (List Int) := do
  match indices with
  | .set items =>
    spend items.length
    return ← items.mapM (m := Except String) (Expr.int env)
  | .range start step stop =>
    let a ← start.int env
    let d ← (step.mapM (Expr.int env)).map (·.getD 1)
    let b ← stop.int env
    if d == 0 then throw "OpenQASM loop step cannot be zero"
    let n := if (d > 0 && b < a) || (d < 0 && a < b) then 0 else (b - a).natAbs / d.natAbs + 1
    spend n
    return (List.range n).map fun i => a + Int.ofNat i * d

private def Modifier.wires (m : Modifier) (values : Values) : Except String Nat := do
  match m with
  | .ctrl _ count =>
    let n ← count.int values
    unless 0 < n do throw "control count must be positive"
    return n.toNat
  | _ => return 0

private partial def modified (mods : List Modifier) (values : Values) (wires : List Ref)
    (base : List Ref → Expand (List Primitive)) : Expand (List Primitive) := do
  match mods with
  | [] => base wires
  | m :: rest =>
    let n ← m.wires values
    let (extra, innerWires) := wires.splitAt n
    unless extra.length == n do throw "not enough control operands"
    let inner ← modified rest values innerWires base
    match m with
    | .inv =>
      let inverse := inner.reverse.flatMap invert
      spend inverse.length
      return inverse
    | .pow exponent =>
      let k ← exponent.int values
      let body := if k < 0 then inner.reverse.flatMap invert else inner
      if body.isEmpty then return []
      spend (k.natAbs * body.length)
      return (List.replicate k.natAbs body).flatten
    | .ctrl negative _ =>
      let controlled := (← inner.mapM (control extra)).flatten
      if !negative || controlled.isEmpty then return controlled
      if n > 1 then
        -- OpenQASM applies U unless every control is one. Undo U on that subspace.
        let inverse := controlled.reverse.flatMap invert
        spend inverse.length
        return inner ++ inverse
      spend (2 * extra.length)
      let flips := extra.map fun q => Primitive.mk .x [] [q]
      return flips ++ controlled ++ flips

mutual
private partial def applyGate (s : Scope) (f : Frame) (mods : List Modifier) (name : String)
    (args : List Expr) (operands : List Operand) : Expand (List Primitive) := do
  let values ← args.mapM (m := Except String) fun arg => do
    (← arg.eval f.values s.binary).asAngle s.binary
  let actual ← operands.mapM (m := Except String) (f.operand s)
  let widths := actual.filterMap Prod.snd
  let count := widths.headD 1
  unless widths.all (· == count) do throw s!"incompatible register widths for {name}"
  spend count
  let mut primitive := #[]
  for i in [:count] do
    let wires := actual.map fun (q, width) => if width.isSome then {q with index := some i} else q
    unless (Std.TreeSet.ofList (wires.map fun q => q.name ++ ":" ++ toString q.index)).size == wires.length do
      throw s!"duplicate quantum operand in {name}"
    let calls ← modified mods f.values wires fun wires => do
      if let some d := s.gates[name]? then
        unless d.order < f.before do throw s!"gate '{name}' must be defined before use"
        unless values.length == d.params.length && wires.length == d.wires.length do
          throw s!"wrong number of angles or wires for {name}"
        -- Gate formals are angles, even when the caller supplies an integer.
        let locals := (d.params.zip values).foldl (fun env (name, value) =>
          env.insert name value) d.constants
        let formals := Std.TreeMap.ofList (d.wires.zip wires)
        bodyCalls s ⟨locals, some formals, d.order⟩ d.body
      else
        normalize name (values.map fun a => IR.Angle.closed a.rad a.pi) wires
    primitive := primitive ++ calls.toArray
  return primitive.toList

private partial def bodyCalls (s : Scope) (initial : Frame) (body : List Node) : Expand (List Primitive) := do
  let mut frame := initial
  let mut result := #[]
  for stmt in body do
    match stmt with
    | .apply mods name args wires =>
      result := result ++ (← applyGate s frame mods name args wires).toArray
    | .loop name unsigned width indices statements =>
      let t : IntegerType := ⟨unsigned, width⟩
      for i in ← indices.values frame.values do
        t.check i
        let f := { frame with values := frame.values.insert name (t.scalar i) }
        result := result ++ (← bodyCalls s f statements).toArray
    | .constant name unsigned width value =>
      let scalar ← value.declaredInt frame.values ⟨unsigned, width⟩
      frame := { frame with values := frame.values.insert name scalar }
    | _ => throw "only static gates, constants and loops are supported in a gate body or loop"
  return result.toList
end

private def branchArm (s : Scope) (f : Frame) (nodes : List Node) : Expand (List Action) := do
  let mut actions := #[]
  for node in nodes do
    match node with
    | .apply mods name args operands =>
      let calls ← applyGate s f mods name args operands
      actions := actions ++ (calls.flatMap Primitive.actions).toArray
    | .reset target => actions := actions.push (← resetAction f.values target)
    | .barrier targets => actions := actions.push (← barrierAction f.values targets)
    | _ => throw "only gates, reset and barriers are supported inside a branch"
  return actions.toList

private partial def bodyStatements (s : Scope) (initial : Frame) (body : List Node) :
    Expand (List Statement) := do
  let mut frame := initial
  let mut stmts := #[]
  for node in body do
    match node with
    | .measure src dest =>
      spend 1
      let source ← src.address frame.values
      let target ← dest.mapM (m := Except String) (Operand.address · frame.values)
      stmts := stmts.push (.measure source target)
    | .copy dest src =>
      spend 1
      stmts := stmts.push (.copyOut (← dest.address frame.values) (← src.address frame.values))
    | .reset target =>
      stmts := stmts.push (.action (← resetAction frame.values target))
    | .barrier targets =>
      stmts := stmts.push (.action (← barrierAction frame.values targets))
    | .constant name unsigned width value =>
      let scalar ← value.declaredInt frame.values ⟨unsigned, width⟩
      frame := { frame with values := frame.values.insert name scalar }
    | .loop name unsigned width indices statements =>
      let t : IntegerType := ⟨unsigned, width⟩
      for i in ← indices.values frame.values do
        t.check i
        let f := { frame with values := frame.values.insert name (t.scalar i) }
        stmts := stmts ++ (← bodyStatements s f statements).toArray
    | .apply mods name args operands =>
      let calls ← applyGate s frame mods name args operands
      stmts := stmts ++ ((calls.flatMap Primitive.actions).map Statement.action).toArray
    | .branch bit yes no =>
      spend 1
      stmts := stmts.push (.branch (← bit.address frame.values) (← branchArm s frame yes)
        (← branchArm s frame no))
    | _ => throw "unsupported statement in static loop"
  return stmts.toList

private def expand (nodes : List Node) (stdgates binary : Bool) : Expand Program := do
  let mut scope : Scope := { binary }
  let mut stmts := #[]
  for node in nodes do
    let frame : Frame := ⟨scope.constants, none, scope.gates.size⟩
    match node with
    | .plain stmt =>
      if let .declare .qubit name size _ := stmt then
        if size == some 0 then throw "empty quantum register"
        scope := { scope with wires := scope.wires.insert name size }
      stmts := stmts.push stmt
    | .declare kind name width initial =>
      let size ← width.mapM (m := Except String) fun e => do
        let n ← e.int scope.constants
        unless 0 < n do throw s!"invalid register width for '{name}'"
        return n.toNat
      let source ← initial.mapM (m := Except String) (Operand.address · scope.constants)
      if kind == .qubit then
        scope := { scope with wires := scope.wires.insert name size }
      stmts := stmts.push (.declare kind name size source)
    | .define name params wires body =>
      if scope.gates.contains name || (stdgates && isStandardGateName name) ||
          ["U", "gphase"].contains name then
        throw s!"duplicate gate definition '{name}'"
      let names := params ++ wires
      unless (Std.TreeSet.ofList names).size == names.length do throw s!"duplicate parameter in '{name}'"
      unless !wires.isEmpty do throw s!"gate '{name}' requires a quantum parameter"
      let d : Definition := ⟨params, wires, body, scope.constants, scope.gates.size⟩
      scope := { scope with gates := scope.gates.insert name d }
    | .constant name unsigned width value =>
      if scope.constants.contains name then throw s!"duplicate constant '{name}'"
      let scalar ← value.declaredInt scope.constants ⟨unsigned, width⟩
      scope := { scope with constants := scope.constants.insert name scalar }
    | _ =>
      stmts := stmts ++ (← bodyStatements scope frame [node]).toArray
  return ⟨stmts.toList⟩

def elaborate (nodes : List Node) (stdgates := true) (binary := false) : Except String Program :=
  (expand nodes stdgates binary).run' defaultExpansionLimit

end LLVQM.OpenQASM.Static
