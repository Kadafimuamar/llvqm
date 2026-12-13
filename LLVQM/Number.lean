import Std.Internal.Parsec

namespace LLVQM.Number
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Preserve the distinction between integer and floating literals, including
forms such as 2. and 2e0 whose floating-point values happen to be integral. -/
inductive Literal where
  | integer (n : Int)
  | floating (x : Float)
  deriving Inhabited

def Literal.toFloat : Literal → Float
  | .integer n => n.toFloat
  | .floating x => x

private def maxExponent : Nat := 4096

private def literalParts : Parser (Nat × Option Int) := do
  let whole ← manyChars digit
  let fraction ← optional (skipChar '.' *> manyChars digit)
  let frac := fraction.getD ""
  let some m := (whole ++ frac).toNat? | fail "expected a number"
  let mut e := -(frac.length : Int)
  if (← peek?) == some 'e' || (← peek?) == some 'E' then
    skip
    let neg ← (skipChar '-' *> pure true) <|> (optional (skipChar '+') *> pure false)
    let exponent ← digits
    if exponent > maxExponent then fail "exponent too large"
    e := e + (if neg then -(exponent : Int) else (exponent : Int))
  else if fraction.isNone then return (m, none)
  return (m, some e)

def literal : Parser Literal := do
  let (m, exponent) ← literalParts
  let some e := exponent | return .integer m
  let x := Float.ofScientific m (e < 0) e.natAbs
  unless x.isFinite do fail "non-finite number"
  return .floating x

/-- The literal as written, together with its lexical integer type. -/
def exactLiteral : Parser (Rat × Bool) := do
  let (m, exponent) ← literalParts
  match exponent with
  | none => return (m, true)
  | some e => return ((m : Rat) * (10 : Rat) ^ e, false)

/-- Write a terminating rational as a floating literal, without rounding or
    converting the numerator or denominator to binary64 first. -/
def terminatingDecimal (q : Rat) : Option String := Id.run do
  let mut den := q.den
  let mut twos := 0
  let mut fives := 0
  while den % 2 == 0 do
    den := den / 2
    twos := twos + 1
  while den % 5 == 0 do
    den := den / 5
    fives := fives + 1
  if den != 1 then return none
  let places := max twos fives
  let mantissa := q.num.natAbs * 2^(places - twos) * 5^(places - fives)
  let sign := if q.num < 0 then "-" else ""
  let digits := toString mantissa
  if places ≤ maxExponent then return some s!"{sign}{digits}e-{places}"
  let point := digits.length - places
  if point == 0 then
    let zeros := String.ofList (List.replicate (places - digits.length) '0')
    return some (sign ++ "0." ++ zeros ++ digits)
  return some s!"{sign}{digits.take point}.{digits.drop point}"

def Literal.checkedFloat (v : Literal) : Except String Float := do
  let x := v.toFloat
  unless x.isFinite do throw "non-finite number"
  return x

def Literal.finiteFloat (v : Literal) : Parser Float :=
  match v.checkedFloat with
  | .ok x => pure x
  | .error e => fail e

def Literal.combine (op : Char) (lhs rhs : Literal) : Except String Literal := do
  match lhs, rhs with
  | .integer a, .integer b =>
    if op == '/' && b == 0 then throw "division by zero in angle"
    -- Match Qiskit's floor division for signed integer constants.
    return .integer (match op with
      | '+' => a + b | '-' => a - b | '*' => a * b | _ => a.fdiv b)
  | _, _ =>
    let a ← lhs.checkedFloat
    let b ← rhs.checkedFloat
    if op == '/' && b == 0 then throw "division by zero in angle"
    let x := match op with
      | '+' => a + b | '-' => a - b | '*' => a * b | _ => a / b
    unless x.isFinite do throw "non-finite angle"
    return .floating x

def decimal : Parser Float := literal >>= Literal.finiteFloat

/-- LLVM also allows doubles written as their IEEE 754 bit pattern. -/
def llvmDouble : Parser Float := do
  if (← optional (skipString "0x" <|> skipString "f0x")).isSome then
    let mut n : Nat := 0
    for _ in [:16] do
      let d ← hexDigit
      n := 16 * n + (if d.isDigit then d.toNat - 48 else d.toLower.toNat - 87)
    let x := Float.ofBits n.toUInt64
    unless x.isFinite do fail "non-finite double"
    return x
  let neg ← optional (skipChar '-')
  let x ← decimal
  return if neg.isSome then -x else x

/-- Lean's default Float printer rounds to six fractional places. Instead,
convert the exact dyadic value to decimal and round to 17 significant digits
to preserve binary64 values across both textual formats. -/
def render (x : Float) : String := Id.run do
  let bits := x.toBits.toNat
  let sign := if bits ≥ 2^63 then "-" else ""
  if x == 0 then return sign ++ "0.0"
  let exp := bits / 2^52 % 2048
  let sig := bits % 2^52 + if exp == 0 then 0 else 2^52
  let places : Nat := 1075 - max exp 1
  let exactValue := sig * 5^places * 2^(exp - 1075)
  let cut := (toString exactValue).length - 17
  let scale := 10^cut
  let rounded := (exactValue + scale / 2) / scale
  let dec := toString rounded
  let point := Int.ofNat (dec.length + cut) - Int.ofNat places
  let digits := (dec.dropEndWhile (· == '0')).copy
  let zeros := fun n => String.ofList (List.replicate n '0')
  if point < -4 || point > 17 then
    let tail := if digits.length == 1 then "0" else (digits.drop 1).copy
    return s!"{sign}{digits.take 1}.{tail}e{point - 1}"
  if point ≤ 0 then return sign ++ "0." ++ zeros point.natAbs ++ digits
  if point.toNat ≥ digits.length then
    return sign ++ digits ++ zeros (point.toNat - digits.length) ++ ".0"
  return s!"{sign}{digits.take point.toNat}.{digits.drop point.toNat}"

end LLVQM.Number
