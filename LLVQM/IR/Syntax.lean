import LLVQM.IR.Gate
import LLVQM.IR.Theory

/-! LLVQM IR is line oriented. One space separates fields in canonical output.
    Extra horizontal whitespace, blank lines and #-comments are insignificant. -/
namespace LLVQM.IR

inductive Line where
  | theory (name : String)
  | use (name : String)
  | op (name arity : String)
  | law (vars : String) (body : List String)
  | bind (name : String) (body : List String)
  | angle (name : String)
  | qubit (name : String)
  | gate (name : String) (fields : List String)
  | measure (name : String)
  | readout
  | output (name shape : String) (slots : List String)
  deriving Repr, DecidableEq

abbrev Tokens := List (List String)

def fields (s : String) : List String :=
  ((s.takeWhile (· != '#')).toString.splitToList Char.isWhitespace).filter (· != "")

def lex (src : String) : Tokens :=
  ((src.splitOn "\n").map fields).filter (· != [])

/-- Every physical line is consumed, including empty and comment-only lines. -/
inductive Lexes : List String → Tokens → Prop where
  | nil : Lexes [] []
  | blank {s ss ts} : fields s = [] → Lexes ss ts → Lexes (s :: ss) ts
  | row {s ss ts} : fields s ≠ [] → Lexes ss ts → Lexes (s :: ss) (fields s :: ts)

theorem lex_sound (src : String) : Lexes (src.splitOn "\n") (lex src) := by
  unfold lex
  induction src.splitOn "\n" with
  | nil => exact .nil
  | cons s ss ih =>
    by_cases h : fields s = []
    · simpa [h] using Lexes.blank h ih
    · simpa [h] using Lexes.row h ih

def Line.tokens : Line → List String
  | .theory s => ["theory", s]
  | .use s => ["use", s]
  | .op s n => ["op", s, n]
  | .law n xs => "axiom" :: n :: xs
  | .bind s xs => "bind" :: s :: xs
  | .angle s => ["angle", s]
  | .qubit s => ["qubit", s]
  | .gate s xs => "gate" :: s :: xs
  | .measure s => ["measure", s]
  | .readout => ["readout"]
  | .output s shape slots => "output" :: s :: shape :: slots

def headerVersion : List String → Option Nat
  | ["llq", "1"] => some 1
  | ["llq", "2"] => some 2
  | _ => none

def Line.acceptedIn (version : Nat) : Line → Bool
  | .readout | .output .. => version == 2
  | _ => true

/-- Concrete grammar at the token boundary, independent of the decoder. -/
def Grammar (src : String) (ls : List Line) : Prop :=
  ∃ header version, headerVersion header = some version ∧
    Lexes (src.splitOn "\n") (header :: ls.map Line.tokens) ∧
    ls.all (Line.acceptedIn version) = true

def decode : List String → Option Line
  | ["theory", s] => some (.theory s)
  | ["use", s] => some (.use s)
  | ["op", s, n] => some (.op s n)
  | "axiom" :: n :: xs => some (.law n xs)
  | "bind" :: s :: xs => some (.bind s xs)
  | ["angle", s] => some (.angle s)
  | ["qubit", s] => some (.qubit s)
  | "gate" :: s :: xs => some (.gate s xs)
  | ["measure", s] => some (.measure s)
  | ["readout"] => some .readout
  | "output" :: s :: shape :: slots => some (.output s shape slots)
  | _ => none

private def decodeRows (rows : Tokens) : Except String (List Line) :=
  rows.mapM fun row =>
    match decode row with
    | some l => pure l
    | none => throw s!"invalid statement: {String.intercalate " " row}"

def parse (s : String) : Except String (List Line) := do
  let header :: rows := lex s | throw "expected llq 1 or llq 2"
  let some version := headerVersion header | throw "expected llq 1 or llq 2"
  let ls ← decodeRows rows
  if ls.all (Line.acceptedIn version) then return ls
  else throw "readout declarations require llq 2"

theorem decode_sound {xs : List String} {l : Line} (h : decode xs = some l) :
    xs = l.tokens := by
  unfold decode at h
  split at h <;> cases h <;> rfl

private theorem rows_sound {xs : Tokens} {ls : List Line}
    (h : decodeRows xs = .ok ls) :
    xs = ls.map Line.tokens := by
  unfold decodeRows at h
  induction xs generalizing ls with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases e : decode x with
    | none => simp [e, throw, bind, Except.bind] at h
    | some l =>
      simp only [e, pure, Except.pure, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i ys hy
        cases h
        rw [decode_sound e, ih hy]; rfl

theorem parse_sound {s : String} {ls : List Line} (h : parse s = .ok ls) : Grammar s ls := by
  unfold parse at h
  unfold Grammar
  have hl := lex_sound s
  cases hx : lex s with
  | nil => simp [hx, throw] at h
  | cons header rows =>
    cases hv : headerVersion header with
    | none => simp [hx, hv, throw] at h
    | some version =>
      simp only [hx, hv] at h
      cases hd : decodeRows rows with
      | error => simp [hd, bind, Except.bind] at h
      | ok decoded =>
        by_cases ha : decoded.all (Line.acceptedIn version) = true
        · simp [hd, ha, bind, Except.bind, pure, Except.pure] at h
          subst ls
          rw [hx, rows_sound hd] at hl
          exact ⟨header, version, hv, hl, ha⟩
        · simp [hd, ha, bind, Except.bind, throw] at h

/-- Signed rational multiple of one formal generator. Empty name denotes a radian. -/
structure Piece where
  factor : Rat
  symbol : String
  deriving DecidableEq, Repr

abbrev Angle := List Piece

def ident (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_' || c.toNat ≥ 128) &&
    cs.all fun x => x.isAlphanum || x == '_' || x.toNat ≥ 128

/-- A structural relation on source fields and their denotations. -/
inductive FieldsOf {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : FieldsOf rel [] []
  | cons {a b as bs} : rel a b → FieldsOf rel as bs → FieldsOf rel (a :: as) (b :: bs)

theorem fieldsOf_map {α β : Type} {f : α → Option β} {rel : α → β → Prop}
    (ok : ∀ {a b}, f a = some b → rel a b) {as bs}
    (h : List.mapM f as = some bs) : FieldsOf rel as bs := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hy : xs.mapM f <;>
      simp [hx, hy] at h
    subst bs
    exact .cons (ok hx) (ih hy)

/-- The grammar fixes the *value* of each numerator, including its sign.
    Tokenization and decimal conversions are the primitive operations here. -/
inductive Numerator : List String → Int → String → Prop where
  | radian {x k} : x.toInt? = some k → Numerator [x] k ""
  | positive {x : String} : x.startsWith "-" = false → x.toInt? = none → Numerator [x] 1 x
  | negative {x : String} : x.startsWith "-" = true → x.toInt? = none →
      Numerator [x] (-1) (x.drop 1).toString
  | scaled {a : String} {b k} : a.toInt? = some k → Numerator [a,b] k b

inductive Fraction : List String → String → Nat → Prop where
  | whole {s} : Fraction [s] s 1
  | divided {s} {d : String} {n} : d.toNat? = some n → 0 < n → Fraction [s,d] s n

inductive ParsesPiece (params : List String) (s : String) : Piece → Prop where
  | intro {num den k x} : Fraction (s.splitOn "/") num den →
      Numerator (num.splitOn "*") k x →
      (x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params) →
      ParsesPiece params s ⟨(k : Rat) / (den : Rat), if x = "π" then "pi" else x⟩

def ParsesAngle (params : List String) (s : String) (a : Angle) : Prop :=
  FieldsOf (ParsesPiece params) (s.splitOn "+") a

private def fraction? : List String → Option (String × Nat)
  | [a] => some (a, 1)
  | [a,b] => do
    let n ← b.toNat?
    guard (0 < n)
    return (a,n)
  | _ => none

private def numerator? : List String → Option (Int × String)
  | [a,b] => do return (← a.toInt?, b)
  | [a] => match a.toInt? with
    | some k => some (k, "")
    | none => if a.startsWith "-" then some (-1, (a.drop 1).toString) else some (1,a)
  | _ => none

private theorem fraction_sound {xs a d} (h : fraction? xs = some (a,d)) :
    Fraction xs a d := by
  unfold fraction? at h
  split at h
  · cases h; exact .whole
  · rename_i x y
    cases e : y.toNat? with
    | none => simp [e] at h
    | some n =>
      by_cases hn : 0 < n
      · simp [e, hn] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .divided e hn
      · simp [e, hn, guard] at h; cases h
  · cases h

private theorem numerator_sound {xs k x} (h : numerator? xs = some (k,x)) :
    Numerator xs k x := by
  unfold numerator? at h
  split at h
  · rename_i a b
    cases e : a.toInt? with
    | none => simp [e] at h
    | some i =>
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .scaled e
  · rename_i a
    cases e : a.toInt? with
    | some i => rw [e] at h; cases h; exact .radian e
    | none =>
      rw [e] at h
      cases s : a.startsWith "-" <;> simp [s] at h <;> obtain ⟨rfl,rfl⟩ := h
      · exact .positive s e
      · exact .negative s e
  · cases h

def piece? (params : List String) (s : String) : Option Piece := do
  let (num, den) ← fraction? (s.splitOn "/")
  let (k, x) ← numerator? (num.splitOn "*")
  guard (x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params)
  return ⟨(k : Rat) / (den : Rat), if x == "π" then "pi" else x⟩

def angle? (params : List String) (s : String) : Option Angle :=
  (s.splitOn "+").mapM (piece? params)

theorem piece_sound {params s p} (h : piece? params s = some p) : ParsesPiece params s p := by
  unfold piece? at h
  cases f : fraction? (s.splitOn "/") with
  | none => simp [f] at h
  | some v =>
    rcases v with ⟨num, den⟩
    cases g : numerator? (num.splitOn "*") with
    | none => simp [f,g] at h
    | some kv =>
      rcases kv with ⟨k,x⟩
      by_cases hx : x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params
      · have orig := hx
        simp at hx
        simp [f,g,hx,guard] at h
        subst p
        exact .intro (fraction_sound f) (numerator_sound g) orig
      · simp only [String.isSome_toInt?] at hx
        simp [f,g,hx,guard] at h; cases h

theorem angle_sound {params s a} (h : angle? params s = some a) : ParsesAngle params s a :=
  fieldsOf_map piece_sound h

end LLVQM.IR
