import LLVQM.IR.Syntax
import LLVQM.IR.Postfix
import Std.Data.TreeMap.Lemmas

/-! LLVQM IR uses a declaration section, unitary gates, then terminal readout.
    The checker constructs a derivation of the declarative transition rules. -/
namespace LLVQM.IR

structure Equation where
  vars : Nat
  lhs : List String
  rhs : List String
  deriving Repr, DecidableEq

inductive Feature where
  | hadamard | phase | cyclotomic | half
  deriving Repr, DecidableEq, Inhabited

structure Call where
  gate : Gate
  args : List Angle
  wires : List Nat
  deriving Repr, DecidableEq

structure OutputRegister where
  name : String
  width : Option Nat
  slots : List Nat
  deriving Repr, DecidableEq

def OutputRegister.shape (r : OutputRegister) : String :=
  r.width.elim "bit" (fun n => s!"bit[{n}]")

structure Program where
  theory : Option String := none
  ops : List (String × Nat) := []
  laws : List Equation := []
  imports : List Feature := []
  hTerm : List String := ["h"]
  params : List String := []
  qubits : List String := []
  code : List Call := []
  /-- Wires measured at the end of the circuit, in measurement slot order. -/
  outputs : List Nat := []
  /-- Named registers in reverse declaration order. `none` uses positional LLQ 1 readout. -/
  readout : Option (List OutputRegister) := none
  deriving Repr, DecidableEq

def Program.outputRegisters (p : Program) : List OutputRegister := p.readout.toList.flatten.reverse

def Program.publicSlots (p : Program) : List Nat :=
  if p.readout.isNone then List.range p.outputs.length else p.outputRegisters.flatMap (·.slots)

def Program.publicWires (p : Program) : List Nat :=
  if p.readout.isNone then p.outputs else
    let measured := p.outputs.toArray
    p.publicSlots.filterMap (measured[·]?)

def feature? : String → Option Feature
  | "hadamard" => some .hadamard
  | "phase" => some .phase
  | "cyclotomic" => some .cyclotomic
  | "half" => some .half
  | _ => none

def Call.needs (c : Call) : List Feature :=
  let angles : List Feature :=
    if c.args.isEmpty then [] else
      if c.args.any (fun a => a.any (·.symbol == "pi")) then [.phase, .cyclotomic] else [.phase]
  let fixed : List Feature := match c.gate with
    | .h | .ch | .rx | .crx => [.hadamard]
    | .sx => [.hadamard, .cyclotomic]
    | .y | .cy | .s | .sdg | .t | .tdg => [.cyclotomic]
    | .ry | .cry | .u | .u3 | .cu => [.half, .cyclotomic]
    | _ => []
  fixed ++ angles

def Program.needs (p : Program) : List Feature := (p.code.flatMap Call.needs).eraseDups

def Program.assumptions (p : Program) : List Feature :=
  if p.theory.isSome then p.imports else p.needs

def Program.declared (p : Program) : Theory where
  law {n} t u := ∃ e ∈ p.laws, e.vars = n ∧ readTerm p.ops n e.lhs = some t ∧
      readTerm p.ops n e.rhs = some u

theorem Program.declared_sound {p : Program} {n} {a b : Term n} (h : p.declared.law a b) :
    ∃ e ∈ p.laws, e.vars = n ∧ ParsesTerm p.ops n e.lhs a ∧ ParsesTerm p.ops n e.rhs b := by
  obtain ⟨e,he,hn,l,r⟩ := h
  exact ⟨e,he,hn,readTerm_sound l,readTerm_sound r⟩

def Program.coeffH (p : Program) : Term 0 :=
  (readTerm p.ops 0 p.hTerm).getD (.const "h")

instance (p : Program) {n} (a b : Term n) : Decidable (p.declared.law a b) := by
  unfold Program.declared
  dsimp
  infer_instance

def adj {n} (a : Term n) : Term n := .app .adj fun _ => a

def Program.explicitH (p : Program) : Prop :=
  p.declared.law (adj p.coeffH) p.coeffH ∧
  p.declared.law ((1 + 1) * p.coeffH * p.coeffH) 1

instance (p : Program) : Decidable p.explicitH := by unfold Program.explicitH; infer_instance

/-- A checked derivation of the H laws from a self-adjoint root and its inverse. -/
def Program.inverseH (p : Program) : Prop :=
  p.declared.law (adj (Term.const "s" : Term 0)) (.const "s") ∧
  p.declared.law ((Term.const "s" : Term 0) * .const "s") (1 + 1) ∧
  p.declared.law (.const "s" * p.coeffH) 1

instance (p : Program) : Decidable p.inverseH := by unfold Program.inverseH; infer_instance

def Program.provides (p : Program) (r : Feature) : Prop :=
  r ∈ p.assumptions ∨ (r = .hadamard ∧ (p.explicitH ∨ p.inverseH))

instance (p : Program) (r : Feature) : Decidable (p.provides r) := by
  unfold Program.provides Program.explicitH Program.inverseH; infer_instance

def Program.beforeReadout (p : Program) : Prop := p.outputs = [] ∧ p.readout = none
instance (p : Program) : Decidable p.beforeReadout := by unfold Program.beforeReadout; infer_instance

def Program.decl (p : Program) : Prop := p.code = [] ∧ p.beforeReadout
instance (p : Program) : Decidable p.decl := by unfold Program.decl; infer_instance

def Program.fresh (p : Program) (s : String) : Prop :=
  ident s = true ∧ s ∉ ["pi","π","h","neg","star"] ∧
  s ∉ p.params ∧ s ∉ p.qubits ∧ p.ops.lookup s = none
instance (p : Program) (s : String) : Decidable (p.fresh s) := by
  unfold Program.fresh; infer_instance

def address (p : Program) (s : String) : Option Nat :=
  if s ∈ p.qubits then some (p.qubits.idxOf s) else none

def ResolvesWire (p : Program) (name : String) (i : Nat) : Prop :=
  p.qubits[i]? = some name

theorem address_sound {p s i} (h : address p s = some i) : ResolvesWire p s i := by
  unfold address at h
  split at h
  · rename_i hm
    cases h
    unfold ResolvesWire
    have hi := List.idxOf_lt_length_of_mem hm
    rw [List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  · cases h

def Operands (p : Program) (s : String) (c : Call) : Prop :=
  p.beforeReadout ∧ c.gate.name = s ∧
  c.args.length = c.gate.parameters ∧ c.wires.length = c.gate.arity ∧
  c.wires.Nodup ∧ ∀ i ∈ c.wires, i < p.qubits.length

instance (p : Program) (s : String) (c : Call) : Decidable (Operands p s c) := by
  unfold Operands; infer_instance

/-- Gate operands and angles are checked separately. The last operands are wires. -/
def Fits (p : Program) (s : String) (xs : List String) (c : Call) : Prop :=
  Operands p s c ∧
  FieldsOf (ParsesAngle p.params) (xs.take c.gate.parameters) c.args ∧
  FieldsOf (ResolvesWire p) (xs.drop c.gate.parameters) c.wires

def OutputRegister.fits (r : OutputRegister) (registers : List OutputRegister) (measurements : Nat) : Prop :=
  ident r.name = true ∧ r.name ∉ registers.map (·.name) ∧
  0 < r.width.getD 1 ∧ r.slots.length = r.width.getD 1 ∧ ∀ i ∈ r.slots, i < measurements

instance (r : OutputRegister) (rs : List OutputRegister) (n : Nat) : Decidable (r.fits rs n) := by
  unfold OutputRegister.fits; infer_instance

private def parseWidth (shape : String) : Option (Option Nat) := do
  if shape == "bit" then return none
  let width ← shape.dropPrefix? "bit["
  let width ← width.toString.dropSuffix? "]"
  return some (← width.toString.toNat?)

inductive Step : Program → Line → Program → Prop where
  | theory (s) (v : ident s = true) : Step {} (.theory s) {theory := some s}
  | use (p s f) (d : p.decl) (e : p.theory.isSome) (v : feature? s = some f) :
      Step p (.use s) {p with imports := f :: p.imports}
  | op (p s k n) (d : p.decl) (v : p.fresh s) (a : k.toNat? = some n) :
      Step p (.op s k) {p with ops := (s,n) :: p.ops}
  | law (p k xs e) (d : p.decl) (a : k.toNat? = some e.vars)
      (splitEq : xs = e.lhs ++ "=" :: e.rhs)
      (l : ∃ a, ParsesTerm p.ops e.vars e.lhs a)
      (r : ∃ b, ParsesTerm p.ops e.vars e.rhs b) :
      Step p (.law k xs) {p with laws := e :: p.laws}
  | bindH (p xs) (d : p.decl) (a : p.hTerm = ["h"] ∧ xs ≠ ["h"])
      (v : ∃ a, ParsesTerm p.ops 0 xs a) :
      Step p (.bind "h" xs) {p with hTerm := xs}
  | angle (p s) (d : p.decl) (v : p.fresh s) :
      Step p (.angle s) {p with params := s :: p.params}
  | qubit (p s) (d : p.decl) (v : p.fresh s) :
      Step p (.qubit s) {p with qubits := p.qubits ++ [s]}
  | gate (p s xs c) (v : Fits p s xs c) :
      Step p (.gate s xs) {p with code := p.code ++ [c]}
  | measure (p s i) (a : ResolvesWire p s i) (v : i ∉ p.outputs) (before : p.readout = none) :
      Step p (.measure s) {p with outputs := p.outputs ++ [i]}
  | readout (p) (before : p.readout = none) : Step p .readout {p with readout := some []}
  | output (p s shape slots r rs) (present : p.readout = some rs)
      (name : r.name = s) (width : parseWidth shape = some r.width)
      (indices : slots.mapM String.toNat? = some r.slots) (fits : r.fits rs p.outputs.length) :
      Step p (.output s shape slots) {p with readout := some (r :: rs)}

inductive Elaborates : Program → List Line → Program → Prop
  | nil (p) : Elaborates p [] p
  | cons {p q r l ls} : Step p l q → Elaborates q ls r → Elaborates p (l :: ls) r

private structure GateLookup (p : Program) where
  params : List String
  params_eq : params = p.params
  width : Nat
  width_eq : width = p.qubits.length
  beforeReadout : Bool
  beforeReadout_sound : beforeReadout = true → p.beforeReadout
  address : String → Option Nat
  address_sound : ∀ {name i}, address name = some i → ResolvesWire p name i

private def elaborateGateWith {p : Program} (lookup : GateLookup p) (s : String) (xs : List String) :
    Except String {c // Fits p s xs c} := do
  let some g ← pure (Gate.all.find? (·.name == s)) | throw s!"unknown gate: {s}"
  match ha : (xs.take g.parameters).mapM (angle? lookup.params) with
  | none => throw s!"invalid angle for {s}"
  | some a =>
    match hw : (xs.drop g.parameters).mapM lookup.address with
    | none => throw s!"unknown wire for {s}"
    | some w =>
      if h : lookup.beforeReadout = true ∧ g.name = s ∧ a.length = g.parameters ∧
          w.length = g.arity ∧ w.Nodup ∧ ∀ i ∈ w, i < lookup.width then
        have operands : Operands p s ⟨g, a, w⟩ := by
          exact ⟨lookup.beforeReadout_sound h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            h.2.2.2.2.1, lookup.width_eq ▸ h.2.2.2.2.2⟩
        have args : FieldsOf (ParsesAngle p.params) (xs.take g.parameters) a := by
          rw [← lookup.params_eq]
          exact fieldsOf_map angle_sound ha
        return ⟨_, operands, args, fieldsOf_map lookup.address_sound hw⟩
      throw s!"invalid operands or gate after measurement: {s}"

private def elaborateGate (p : Program) (s : String) (xs : List String) :
    Except String {c // Fits p s xs c} := do
  let some g := Gate.all.find? (·.name == s) | throw s!"unknown gate: {s}"
  let some a := (xs.take g.parameters).mapM (angle? p.params) | throw s!"invalid angle for {s}"
  let some w := (xs.drop g.parameters).mapM (address p) | throw s!"unknown wire for {s}"
  let c : Call := ⟨g, a, w⟩
  if h : Operands p s c ∧ (xs.take g.parameters).mapM (angle? p.params) = some a ∧
      (xs.drop g.parameters).mapM (address p) = some w then
    return ⟨c, ⟨h.1, fieldsOf_map angle_sound h.2.1, fieldsOf_map address_sound h.2.2⟩⟩
  throw s!"invalid operands or gate after measurement: {s}"

private def elaborateOutput {p : Program} {rs : List OutputRegister} (present : p.readout = some rs)
    (name shape : String) (slots : List String) (measurements : Nat) (size : p.outputs.length = measurements)
    (available : Bool) (fresh : available = true → name ∉ rs.map (·.name)) :
    Except String {r : OutputRegister // Step p (.output name shape slots) {p with readout := some (r :: rs)}} := do
  match hw : parseWidth shape, hi : slots.mapM String.toNat? with
  | some width, some refs =>
    let r : OutputRegister := ⟨name, width, refs⟩
    if h : ident name = true ∧ available = true ∧ 0 < width.getD 1 ∧
        refs.length = width.getD 1 ∧ ∀ i ∈ refs, i < measurements then
      have fits : r.fits rs p.outputs.length := ⟨h.1, fresh h.2.1, h.2.2.1, h.2.2.2.1, size ▸ h.2.2.2.2⟩
      return ⟨r, .output _ _ _ _ _ _ present rfl hw hi fits⟩
    throw s!"invalid output name, width or measurement slots: {name}"
  | none, _ => throw s!"invalid output type: {shape}"
  | _, none => throw s!"invalid measurement slot for output: {name}"

def elaborate (p : Program) (l : Line) : Except String { q // Step p l q } :=
  match l with
  | .theory s => do
    if a : p = {} then
      if b : ident s = true then return ⟨_, a.symm ▸ Step.theory s b⟩
    throw "theory must be the first statement and have a valid name"
  | .use s => do
    if d : p.decl ∧ p.theory.isSome then
      if h : (feature? s).isSome then
        return ⟨_, .use _ _ _ d.1 d.2 (Option.some_get h).symm⟩
    throw s!"unknown feature or missing explicit theory: {s}"
  | .op s k => do
    if d : p.decl ∧ p.fresh s then
      if a : k.toNat?.isSome then
        return ⟨_, .op _ _ _ _ d.1 d.2 (Option.some_get a).symm⟩
    throw s!"invalid operation: {s}"
  | .law k xs => do
    let some n := k.toNat? | throw "expected variable count"
    let e : Equation := ⟨n, xs.takeWhile (· != "="), (xs.dropWhile (· != "=")).drop 1⟩
    if h : p.decl ∧ k.toNat? = some e.vars ∧ xs = e.lhs ++ "=" :: e.rhs ∧
        (readTerm p.ops e.vars e.lhs).isSome ∧ (readTerm p.ops e.vars e.rhs).isSome then
      return ⟨_, .law _ _ _ _ h.1 h.2.1 h.2.2.1
        (term_exists h.2.2.2.1) (term_exists h.2.2.2.2)⟩
    throw "invalid equation or undefined operand"
  | .bind name xs => do
    if a : name = "h" then
      if h : p.decl ∧ (p.hTerm = ["h"] ∧ xs ≠ ["h"]) ∧ (readTerm p.ops 0 xs).isSome then
        return ⟨_, a.symm ▸ Step.bindH p xs h.1 h.2.1 (term_exists h.2.2)⟩
    throw "expected one nontrivial, closed binding for h"
  | .angle s => do
    if h : p.decl ∧ p.fresh s then return ⟨_, .angle _ _ h.1 h.2⟩
    throw s!"invalid angle declaration: {s}"
  | .qubit s => do
    if h : p.decl ∧ p.fresh s then return ⟨_, .qubit _ _ h.1 h.2⟩
    throw s!"invalid qubit declaration: {s}"
  | .gate s xs => do
    let c ← elaborateGate p s xs
    return ⟨_, .gate p s xs c.val c.property⟩
  | .measure s => do
    let some i := address p s | throw s!"unknown measurement: {s}"
    if h : address p s = some i ∧ i ∉ p.outputs ∧ p.readout = none then
      return ⟨_, .measure _ _ _ (address_sound h.1) h.2.1 h.2.2⟩
    throw s!"duplicate measurement or measurement after readout: {s}"
  | .readout => do
    if h : p.readout = none then return ⟨_, .readout _ h⟩
    throw "duplicate readout declaration"
  | .output name shape slots => do
    match present : p.readout with
    | none => throw "output declaration requires readout"
    | some rs =>
      let r ← elaborateOutput present name shape slots p.outputs.length rfl
        (!(rs.map (·.name)).contains name) (by simp)
      return ⟨_, r.property⟩

-- The ordered representation remains the source of wire numbers and readout order.
-- The cache keeps the first occurrence, including when scan starts from a caller's program.
private structure OrderedIndex (α : Type) [Ord α] [Std.TransCmp (compare (α := α))] where
  values : Array α
  positions : Std.TreeMap α Nat
  member : ∀ x, x ∈ positions ↔ x ∈ values.toList
  resolves : ∀ {x : α} {i : Nat}, positions[x]? = some i → values[i]? = some x

private def OrderedIndex.empty {α : Type} [Ord α] [Std.TransCmp (compare (α := α))] : OrderedIndex α where
  values := #[]
  positions := ∅
  member := by simp
  resolves := by simp

private def OrderedIndex.push {α : Type} [Ord α] [Std.TransCmp (compare (α := α))] [Std.LawfulEqCmp (compare (α := α))]
    (s : OrderedIndex α) (x : α) : OrderedIndex α :=
  -- Read the old size before pushing, so the array can be updated in place.
  let positions := s.positions.insertIfNew x s.values.size
  let values := s.values.push x
  { values, positions
    member := by
      intro y
      change y ∈ s.positions.insertIfNew x s.values.size ↔ y ∈ (s.values.push x).toList
      rw [Std.TreeMap.mem_insertIfNew, Array.toList_push, List.mem_append, s.member]
      simp only [Std.compare_eq_iff_eq, List.mem_singleton]
      constructor
      · intro h
        exact h.elim (fun e => .inr e.symm) Or.inl
      · intro h
        exact h.elim Or.inr (fun e => .inl e.symm)
    resolves := by
      intro y i h
      change (s.positions.insertIfNew x s.values.size)[y]? = some i at h
      change (s.values.push x)[i]? = some y
      rw [Std.TreeMap.getElem?_insertIfNew] at h
      split at h
      · rename_i same
        have eq : x = y := Std.compare_eq_iff_eq.mp same.1
        cases h
        simp [eq]
      · have found := s.resolves h
        have hi : i < s.values.size := Nat.lt_of_not_ge (by
          intro bound
          rw [Array.getElem?_eq_none_iff.mpr bound] at found
          contradiction)
        rw [Array.getElem?_push_lt hi]
        simpa only [Array.getElem?_eq_getElem hi] using found }

private theorem OrderedIndex.fold_values {α : Type} [Ord α] [Std.TransCmp (compare (α := α))] [Std.LawfulEqCmp (compare (α := α))]
    (s : OrderedIndex α) (xs : List α) :
    (xs.foldl OrderedIndex.push s).values.toList = s.values.toList ++ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, OrderedIndex.push, List.append_assoc]

private theorem OrderedIndex.missing {α : Type} [Ord α] [Std.TransCmp (compare (α := α))] [Std.LawfulEqCmp (compare (α := α))]
    {s : OrderedIndex α} {x : α} (h : s.positions[x]? = none) : x ∉ s.values.toList := by
  intro mem
  have present := Std.TreeMap.mem_iff_isSome_getElem?.mp ((s.member x).mpr mem)
  simp [h] at present

private structure ScanState where
  declarations : Program
  wires : OrderedIndex String
  gates : List Call
  results : OrderedIndex Nat
  names : OrderedIndex String
  names_eq : names.values.toList = (declarations.outputRegisters.map (·.name))

private def ScanState.program (s : ScanState) : Program :=
  { s.declarations with
    qubits := s.wires.values.toList
    code := s.gates.reverse
    outputs := s.results.values.toList }

private def ScanState.ofProgram (p : Program) : ScanState :=
  ⟨{p with qubits := [], code := [], outputs := []},
    p.qubits.foldl OrderedIndex.push OrderedIndex.empty, p.code.reverse,
    p.outputs.foldl OrderedIndex.push OrderedIndex.empty,
    (p.outputRegisters.map (·.name)).foldl OrderedIndex.push OrderedIndex.empty,
    by rw [OrderedIndex.fold_values]; rfl⟩

@[simp] private theorem ScanState.ofProgram_program (p : Program) : (ScanState.ofProgram p).program = p := by
  cases p
  simp [ScanState.ofProgram, ScanState.program, OrderedIndex.fold_values, OrderedIndex.empty]

private def ScanState.lookup (s : ScanState) : GateLookup s.program :=
  ⟨s.declarations.params, rfl, s.wires.values.size, by simp [ScanState.program],
    s.results.values.isEmpty && s.declarations.readout.isNone,
    by simp [ScanState.program, Program.beforeReadout, Bool.and_eq_true], (s.wires.positions[·]?),
    by
      intro name i h
      simpa [ResolvesWire, ScanState.program] using s.wires.resolves h⟩

/-- Keep the verified symbol index and all append-only sections across the
    scan, and materialize their lists at the boundary. -/
private def scanIndexed (s : ScanState) (index : Nat) (ls : List Line) :
    Except (Nat × String) { q // Elaborates s.program ls q } :=
  match ls with
  | [] => .ok ⟨_, .nil _⟩
  | .gate name xs :: rest => do
    let c ← (elaborateGateWith s.lookup name xs).mapError (index, ·)
    let r ← scanIndexed {s with gates := c.val :: s.gates} (index + 1) rest
    have proof : Elaborates ({s.program with code := s.program.code ++ [c.val]}) rest r.val := by
      simpa [ScanState.program] using r.property
    return ⟨r.val, .cons (.gate _ _ _ _ c.property) proof⟩
  | .qubit name :: rest => do
    if h : s.gates.isEmpty = true ∧ s.results.values.isEmpty = true ∧
        s.declarations.readout = none ∧ ident name = true ∧ name ∉ ["pi","π","h","neg","star"] ∧
        name ∉ s.declarations.params ∧ s.wires.positions[name]? = none ∧
        s.declarations.ops.lookup name = none then
      let ⟨hg, hm, hr, hi, hs, hp, hw, ho⟩ := h
      let r ← scanIndexed {s with wires := s.wires.push name} (index + 1) rest
      have d : s.program.decl := by
        simp [Program.decl, Program.beforeReadout, ScanState.program, List.isEmpty_iff.mp hg,
          Array.isEmpty_iff.mp hm, hr]
      have f : s.program.fresh name :=
        ⟨hi, hs, hp, OrderedIndex.missing hw, ho⟩
      have proof : Elaborates ({s.program with qubits := s.program.qubits ++ [name]}) rest r.val := by
        simpa [ScanState.program, OrderedIndex.push] using r.property
      return ⟨r.val, .cons (.qubit _ _ d f) proof⟩
    throw (index, s!"invalid qubit declaration: {name}")
  | .measure name :: rest => do
    match hw : s.wires.positions[name]? with
    | none => throw (index, s!"unknown measurement: {name}")
    | some i =>
      if h : s.results.positions[i]? = none ∧ s.declarations.readout = none then
        let r ← scanIndexed {s with results := s.results.push i} (index + 1) rest
        have proof : Elaborates ({s.program with outputs := s.program.outputs ++ [i]}) rest r.val := by
          simpa [ScanState.program, OrderedIndex.push] using r.property
        return ⟨r.val, .cons (.measure _ _ _ (s.lookup.address_sound hw) (OrderedIndex.missing h.1) h.2) proof⟩
      throw (index, s!"duplicate measurement or measurement after readout: {name}")
  | .output name shape slots :: rest => do
    match hr : s.declarations.readout with
    | none => throw (index, "output declaration requires readout")
    | some rs =>
      have fresh (h : s.names.positions[name]?.isNone = true) : name ∉ rs.map (·.name) := by
        have hn := OrderedIndex.missing (Option.isNone_iff_eq_none.mp h)
        rw [s.names_eq] at hn
        simpa [Program.outputRegisters, hr, List.map_reverse] using hn
      let o ← (elaborateOutput (p := s.program) hr name shape slots s.results.values.size
        (by simp [ScanState.program]) (s.names.positions[name]?.isNone) fresh).mapError (index, ·)
      let next : ScanState := { s with
        declarations := {s.declarations with readout := some (o.val :: rs)}
        names := s.names.push o.val.name
        names_eq := by simp [OrderedIndex.push, s.names_eq, Program.outputRegisters, hr] }
      let r ← scanIndexed next (index + 1) rest
      return ⟨r.val, .cons o.property r.property⟩
  | l :: rest => do
    let q ← (elaborate s.program l).mapError (index, ·)
    let r ← scanIndexed (ScanState.ofProgram q.val) (index + 1) rest
    have proof : Elaborates q.val rest r.val := by simpa using r.property
    return ⟨r.val, .cons q.property proof⟩

private def Program.withPendingGates (p : Program) : List Call → Program
  | [] => p
  | c :: cs => { p with code := p.code ++ (c :: cs).reverse }

private theorem Program.withPendingGates_cons (p : Program) (c : Call) (cs : List Call) :
    p.withPendingGates (c :: cs) =
      { p.withPendingGates cs with code := (p.withPendingGates cs).code ++ [c] } := by
  cases cs <;> simp [Program.withPendingGates, List.reverse_cons, List.append_assoc]

/-- Buffer consecutive gates in reverse order and assemble the gate list once
    at the next distinct statement. The result retains the original derivation. -/
private def scanPending (p : Program) (pending : List Call) (index : Nat) (ls : List Line) :
    Except (Nat × String) { q // Elaborates (p.withPendingGates pending) ls q } :=
  match ls with
  | [] => .ok ⟨_, .nil _⟩
  | .gate s xs :: rest => do
    let c ← (elaborateGate p s xs).mapError (index, ·)
    let r ← scanPending p (c.val :: pending) (index + 1) rest
    have fit : Fits (p.withPendingGates pending) s xs c.val := by
      cases pending <;> exact c.property
    return ⟨r.val, .cons (.gate _ _ _ _ fit) (p.withPendingGates_cons c.val pending ▸ r.property)⟩
  | l :: rest => do
    let q ← (elaborate (p.withPendingGates pending) l).mapError (index, ·)
    let r ← scanPending q.val [] (index + 1) rest
    return ⟨r.val, .cons q.property r.property⟩

/-- Report the zero-based statement index on elaboration failure. Small
    inputs can elaborate directly without constructing an index. -/
def scanWithIndex (p : Program) (ls : List Line) :
    Except (Nat × String) { q // Elaborates p ls q } := do
  if ls.length ≤ 64 then return ← scanPending p [] 0 ls
  let q ← scanIndexed (ScanState.ofProgram p) 0 ls
  have proof : Elaborates p ls q.val := by simpa using q.property
  return ⟨q.val, proof⟩

def scan (p : Program) (ls : List Line) : Except String { q // Elaborates p ls q } :=
  (scanWithIndex p ls).mapError Prod.snd

def Valid (ls : List Line) (p : Program) : Prop :=
  Elaborates {} ls p ∧ ∀ c ∈ p.code, ∀ f ∈ c.needs, p.provides f

theorem infer_sound (p : Program) (h : p.theory = none) :
    ∀ c ∈ p.code, ∀ f ∈ c.needs, p.provides f := by
  intro c hc f hf
  left
  simp [Program.assumptions, h, Program.needs, List.mem_eraseDups]
  exact ⟨c, hc, hf⟩

def check (ls : List Line) : Except String {p // Valid ls p} := do
  let q ← scan {} ls
  let p := q.val
  if ht : p.theory = none then
    return ⟨p, q.property, infer_sound p ht⟩
  if h : ∀ c ∈ p.code, ∀ f ∈ c.needs, p.provides f then
    return ⟨p, q.property, h⟩
  let missing := p.code.zipIdx.flatMap fun (c,i) =>
    (c.needs.eraseDups.filter fun f => !decide (p.provides f)).map fun f => (i+1, c.gate.name, f)
  throw s!"unproved requirements: {repr missing}"

theorem check_sound {ls : List Line} {p : Program} (h : (check ls).map Subtype.val = .ok p) :
    Valid ls p := by
  cases he : check ls with
  | error e => rw [he] at h; cases h
  | ok q => rw [he] at h; cases h; exact q.property

def read (s : String) : Except String Program := do
  let ls ← parse s
  return (← check ls).val

theorem frontend_sound {s : String} {p : Program} (h : read s = .ok p) :
    ∃ ls, Grammar s ls ∧ Valid ls p := by
  unfold read at h
  cases he : parse s with
  | error => rw [he] at h; cases h
  | ok ls =>
    refine ⟨ls, parse_sound he, ?_⟩
    rw [he] at h
    cases hc : check ls with
    | error => simp [hc, bind, Except.bind] at h
    | ok q => simp [hc, bind, Except.bind, pure, Except.pure] at h; subst p; exact q.property

end LLVQM.IR
