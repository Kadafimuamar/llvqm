import LLVQM.Machine

/-! Structured representation of one static QIR entry point. We retain the
ordered result leaves of the output schema. Pointers denote constant indices. -/

namespace LLVQM.QIR

inductive Profile where
  | base | adaptive
  deriving Repr, BEq, Inhabited

/-- A non-measuring QIS call. Doubles precede pointers in the calling convention. -/
inductive Call where
  | unitary (symbol : String) (doubles : List Float) (ptrs : List Nat)
  | reset (ptr : Nat)
  | barrier (ptrs : List Nat)
  deriving Repr, BEq, Inhabited

inductive Statement where
  | call (fn : Call)
  | mz (qubit result : Nat)
  | readBranch (result : Nat) (ifTrue ifFalse : List Call)
  deriving Repr, BEq, Inhabited

structure Module where
  profile : Profile
  requiredQubits : Nat
  requiredResults : Nat
  body : List Statement
  recorded : List Nat
  deriving Repr, BEq, Inhabited

/-- QIS symbol between the __quantum__qis__ prefix and the argument list. -/
def symbol : Gate → String
  | .cx => "cnot__body"
  | .sdg => "s__adj"
  | .tdg => "t__adj"
  | .u => "u__body"
  | g => g.name ++ "__body"

def lookup (s : String) : Option Gate :=
  if s == "cx__body" then some .cx
  else Gate.all.find? (fun g => symbol g == s)

theorem lookup_symbol (g : Gate) : lookup (symbol g) = some g := by
  cases g <;> rfl

def encodeCall : Operation → Call
  | .gate g args qs => .unitary (symbol g) args qs
  | .reset q => .reset q
  | .barrier qs => .barrier qs

def Call.lower : Call → Except String Operation
  | .unitary s args qs =>
    match lookup s with
    | none => .error s!"unsupported QIS symbol __quantum__qis__{s}"
    | some g => .ok (.gate g args qs)
  | .reset q => .ok (.reset q)
  | .barrier qs => .ok (.barrier qs)

def encodeStmt : Instruction → Statement
  | .op op => .call (encodeCall op)
  | .measure q r => .mz q r
  | .branch r yes no => .readBranch r (yes.map encodeCall) (no.map encodeCall)

def Statement.lower : Statement → Except String Instruction
  | .call fn => return .op (← fn.lower)
  | .mz q r => .ok (.measure q r)
  | .readBranch r yes no => return .branch r (← yes.mapM Call.lower) (← no.mapM Call.lower)

/-- Base requires terminal measurements and no reuse of measured qubits.
We also use Adaptive for reset and feedback. -/
def isBase (body : List Statement) : Bool := Id.run do
  let mut measured : Std.HashSet Nat := {}
  for stmt in body do
    match stmt with
    | .call (.reset _) | .readBranch .. => return false
    | .call _ => if !measured.isEmpty then return false
    | .mz q _ =>
      if measured.contains q then return false
      measured := measured.insert q
  return true

def encode (p : Program) : Module :=
  let c := p.circuit
  let body := c.code.map encodeStmt
  ⟨if isBase body then .base else .adaptive, c.qubits, c.results, body, c.outputs⟩

def Module.lower (m : Module) : Except String Program := do
  if m.profile == .base && !isBase m.body then
    throw "reset, feedback or mid-circuit measurement requires the adaptive profile"
  let code ← m.body.mapM Statement.lower
  Circuit.validate ⟨m.requiredQubits, m.requiredResults, code, m.recorded⟩

private theorem mapM_inverse {α β : Type} (f : α → β) (g : β → Except String α)
    (inv : ∀ x, g (f x) = .ok x) (xs : List α) : (xs.map f).mapM g = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, inv, ih]
    rfl

@[simp] theorem lower_call (op : Operation) : (encodeCall op).lower = .ok op := by
  cases op <;> simp [encodeCall, Call.lower, lookup_symbol]

@[simp] theorem lower_stmt (i : Instruction) : (encodeStmt i).lower = .ok i := by
  cases i <;> simp [encodeStmt, Statement.lower, mapM_inverse _ _ lower_call] <;> rfl

/-- The structural QIR conversion, before text serialization, is lossless
for every validated program, including both arms of every branch. -/
@[simp] theorem lower_encode (p : Program) : (encode p).lower = .ok p := by
  unfold encode Module.lower
  cases h : isBase (p.circuit.code.map encodeStmt) <;>
    simp [h, mapM_inverse _ _ lower_stmt] <;> exact p.validate

end LLVQM.QIR
