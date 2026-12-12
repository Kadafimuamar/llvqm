import LLVQM.IR.Theory

namespace LLVQM.IR
abbrev Operations := List (String × Nat)

/-- Declarative stack semantics. Operands are pushed left to right. -/
inductive PostfixStep (ops : Operations) (n : Nat) :
    List (Term n) → String → List (Term n) → Prop where
  | zero {s} : PostfixStep ops n s "0" (0 :: s)
  | one {s} : PostfixStep ops n s "1" (1 :: s)
  | two {s} : PostfixStep ops n s "2" ((1+1) :: s)
  | h {s} : PostfixStep ops n s "h" (.const "h" :: s)
  | neg {a s} : PostfixStep ops n (a :: s) "neg" (-a :: s)
  | star {a s} : PostfixStep ops n (a :: s) "star" (.app .adj (fun _ => a) :: s)
  | add {a b s} : PostfixStep ops n (b :: a :: s) "+" ((a + b) :: s)
  | mul {a b s} : PostfixStep ops n (b :: a :: s) "*" ((a * b) :: s)
  | var {s} {t : String} (i : Fin n) : t.startsWith "?" = true →
      (t.drop 1).toString.toNat? = some i.val → PostfixStep ops n s t (.var i :: s)
  | named {s t k} (args : Fin k → Term n) : ops.lookup t = some k →
      PostfixStep ops n ((List.ofFn args).reverse ++ s) t (.app (.named t k) args :: s)

inductive Postfix (ops : Operations) (n : Nat) :
    List (Term n) → List String → List (Term n) → Prop where
  | nil {s} : Postfix ops n s [] s
  | cons {s t u a as} : PostfixStep ops n s a t → Postfix ops n t as u →
      Postfix ops n s (a :: as) u

def ParsesTerm (ops : Operations) (n : Nat) (ts : List String) (v : Term n) : Prop :=
  Postfix ops n [] ts [v]

private def popArgs {n} (s : List (Term n)) (k : Nat) (h : k ≤ s.length) :
    Fin k → Term n := fun i => s[k - 1 - i.val]'(by have := i.isLt; omega)

private theorem popArgs_spec {n} (s : List (Term n)) (k : Nat) (h : k ≤ s.length) :
    (List.ofFn (popArgs s k h)).reverse ++ s.drop k = s := by
  have eq : List.ofFn (popArgs s k h) = (s.take k).reverse := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left h]
    · intro i hi hj
      rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_take]
      simp [popArgs, Nat.min_eq_left h]
  rw [eq, List.reverse_reverse, List.take_append_drop]

private def token (ops : Operations) (n : Nat) (stack : List (Term n)) (t : String) :
    Option {s // PostfixStep ops n stack t s} :=
  match t, stack with
  | "0", _ => some ⟨_, .zero⟩
  | "1", _ => some ⟨_, .one⟩
  | "2", _ => some ⟨_, .two⟩
  | "star", _ :: _ => some ⟨_, .star⟩
  | "neg", _ :: _ => some ⟨_, .neg⟩
  | "+", _ :: _ :: _ => some ⟨_, .add⟩
  | "*", _ :: _ :: _ => some ⟨_, .mul⟩
  | "h", _ => some ⟨_, .h⟩
  | t, stack =>
    if hv : t.startsWith "?" then
      match hi : (t.drop 1).toString.toNat? with
      | none => none
      | some i => if h : i < n then some ⟨_, .var ⟨i,h⟩ hv hi⟩ else none
    else
      match hk : ops.lookup t with
      | none => none
      | some k =>
        if h : k ≤ stack.length then
          let args := popArgs stack k h
          some ⟨.app (.named t k) args :: stack.drop k, by
            have step := PostfixStep.named (s := stack.drop k) args hk
            rw [popArgs_spec] at step
            exact step⟩
        else none

private def finish (ops : Operations) (n : Nat) (s : List (Term n)) (ts : List String) :
    Option {v // Postfix ops n s ts [v]} :=
  match ts with
  | [] => match s with
    | [v] => some ⟨v, .nil⟩
    | _ => none
  | t :: rest => do
    let s' ← token ops n s t
    let v ← finish ops n s'.val rest
    return ⟨v.val, .cons s'.property v.property⟩

def readTerm (ops : Operations) (n : Nat) (tokens : List String) : Option (Term n) :=
  (finish ops n [] tokens).map Subtype.val

theorem readTerm_sound {ops n ts v} (h : readTerm ops n ts = some v) :
    ParsesTerm ops n ts v := by
  unfold readTerm at h
  cases e : finish ops n [] ts with
  | none => rw [e] at h; cases h
  | some a => rw [e] at h; cases h; exact a.property

theorem term_exists {ops n ts} (h : (readTerm ops n ts).isSome) :
    ∃ v, ParsesTerm ops n ts v := ⟨_, readTerm_sound (Option.some_get h).symm⟩

end LLVQM.IR
