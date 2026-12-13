import LLVQM.IR

/-! Typed interfaces for ordered unitary composition on a shared register. -/
namespace LLVQM.QJIT

open LLVQM.IR

universe u v w z

/-- Declarations, ordered wires and terminal readout belong to the interface.
Fragments contribute only their unitary instructions. -/
structure Frame (width : Nat) where
  layout : Program
  width_eq : layout.qubits.length = width
  no_code : layout.code = []

def Frame.positional (width : Nat) (measured : List (Fin width)) : Frame width :=
  ⟨{ qubits := (List.range width).map (fun i => s!"q{i}"), outputs := measured.map Fin.val },
    by simp, rfl⟩

def Frame.program (frame : Frame width) (code : List Call) : Program :=
  { frame.layout with code }

/-- Type-level arguments may be any Lean sort in the chosen universe. Args
and results may depend on both that type and the width. Runtime decoding
consumes the public bits in the order declared by the frame. -/
structure Signature where
  Args : Sort u → Nat → Sort v
  Result : (T : Sort u) → (width : Nat) → Args T width → Type w
  frame : (T : Sort u) → (width : Nat) → Args T width → Frame width
  decode : (T : Sort u) → (width : Nat) → (args : Args T width) →
    List Bool → Except String (Result T width args)

/-- A reusable export, indexed by the complete signature, including its
coefficient declarations and readout contract. -/
structure Family (sig : Signature.{u,v,w}) where
  code : (T : Sort u) → (width : Nat) → sig.Args T width → List Call

variable {sig : Signature.{u,v,w}}

/-- If interfaces are propositionally equal, transport the export using that
Lean proof. Equal wire counts or equal payload layouts do not suffice. -/
def Family.transport {a b : Signature.{u,v,w}} (h : a = b) (f : Family a) : Family b :=
  h ▸ f

/-- Apply left then right, with one substitution for the linked export. -/
def Family.link (left right : Family sig) : Family sig :=
  ⟨fun T width args => left.code T width args ++ right.code T width args⟩

def Family.program (f : Family sig) (T : Sort u) (width : Nat)
    (args : sig.Args T width) : Program :=
  (sig.frame T width args).program (f.code T width args)

/-- The checked instance retains the exact program selected by the family. -/
def Family.instantiate (f : Family sig) (T : Sort u) (width : Nat)
    (args : sig.Args T width) : Except String { m : Module // m.program = f.program T width args } :=
  let p := f.program T width args
  match h : p.validate with
  | .error e => .error e
  | .ok m => .ok ⟨m, by
      change m.program = p
      unfold Program.validate at h
      split at h
      · contradiction
      · split at h
        · cases h; rfl
        · contradiction⟩

/-- The host decides which type descriptors are in scope. Equality of
descriptors is evidence for equality of the Lean types they denote. -/
structure Scope where
  Key : Type v
  denote : Key → Sort u
  [decEq : DecidableEq Key]

/-- The decoded payload is indexed by the same witness and width that the
linker will substitute. -/
structure Request (scope : Scope.{u,v}) (sig : Signature.{u,w,z}) where
  key : scope.Key
  width : Nat
  args : sig.Args (scope.denote key) width

/-- Match separately supplied payload metadata against the selected type and
index, then transport the typed payload with the two checked equalities. -/
def Request.matchPayload {scope : Scope.{u,v}} {sig : Signature.{u,w,z}}
    (key : scope.Key) (width : Nat) (payload : Request scope sig) :
    Except String (PLift (sig.Args (scope.denote key) width)) := do
  letI := scope.decEq
  let ⟨actual, actualWidth, args⟩ := payload
  if h : actual = key then
    if hn : actualWidth = width then
      return ⟨h ▸ hn ▸ args⟩
    else throw "qJIT payload has a different dependent width"
  else throw "qJIT payload has a different type witness"

/-- Keep the witness and the dependent arguments when returning a result. -/
structure Response (scope : Scope.{u,v}) (sig : Signature.{u,w,z}) where
  request : Request scope sig
  value : sig.Result (scope.denote request.key) request.width request.args

end LLVQM.QJIT
