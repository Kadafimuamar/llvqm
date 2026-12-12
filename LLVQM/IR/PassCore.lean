import LLVQM.IR.Passes

namespace LLVQM.IR

/-- Interpret gates as state transformations, with the involution laws
    for X, CX and CCX on their ordered wires. -/
structure PassModel (State : Type u) where
  applyGate : Call → State → State
  x_twice : ∀ q s, applyGate ⟨.x, [], [q]⟩ (applyGate ⟨.x, [], [q]⟩ s) = s
  cx_twice : ∀ c t s, applyGate ⟨.cx, [], [c, t]⟩ (applyGate ⟨.cx, [], [c, t]⟩ s) = s
  ccx_twice : ∀ a b t s, applyGate ⟨.ccx, [], [a,b,t]⟩ (applyGate ⟨.ccx, [], [a,b,t]⟩ s) = s

def PassModel.eval (model : PassModel State) (code : List Call) (initial : State) : State :=
  code.foldl (fun s c => model.applyGate c s) initial

private theorem PassModel.matching_twice (model : PassModel State) (pass : Pass)
    (call : Call) (h : pass.matches call) (initial : State) :
    model.applyGate call (model.applyGate call initial) = initial := by
  obtain ⟨gate, args, wires⟩ := call
  obtain ⟨hg, ha, hw⟩ := h
  change gate = pass.cancelGate at hg
  change args = [] at ha
  subst gate
  subst args
  cases pass with
  | cancelX =>
    change wires.length = 1 at hw
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hw
    exact model.x_twice q initial
  | cancelCX =>
    change wires.length = 2 at hw
    rw [List.eq_getElem_of_length_eq_two wires hw]
    exact model.cx_twice _ _ initial
  | cancelCCX =>
    change wires.length = 3 at hw
    rw [List.eq_getElem_of_length_eq_three wires hw]
    exact model.ccx_twice _ _ _ initial

private theorem cancelStep_eval (model : PassModel State) (pass : Pass) (call : Call) (suffix : List Call)
    (initial : State) :
    model.eval (pass.cancelStep call suffix) initial = model.eval (call :: suffix) initial := by
  cases suffix with
  | nil => rfl
  | cons next rest =>
    change model.eval (if pass.matches call ∧ call = next then rest else call :: next :: rest) initial = _
    split
    · rename_i h
      obtain ⟨shape, rfl⟩ := h
      change model.eval rest initial =
        model.eval rest (model.applyGate call (model.applyGate call initial))
      rw [model.matching_twice pass call shape]
    · rfl

private theorem cancelAdjacent_eval (model : PassModel State) (pass : Pass) (code : List Call) (initial : State) :
    model.eval (pass.cancelAdjacent code) initial = model.eval code initial := by
  induction code generalizing initial with
  | nil => rfl
  | cons call suffix ih =>
    change model.eval (pass.cancelStep call (pass.cancelAdjacent suffix)) initial = _
    rw [cancelStep_eval]
    exact ih (model.applyGate call initial)

theorem cancelAdjacentX_eval (model : PassModel State) (code : List Call) (initial : State) :
    model.eval (cancelAdjacentX code) initial = model.eval code initial :=
  cancelAdjacent_eval model .cancelX code initial

/-- Every standard pass must preserve evaluation in any model of the gate laws. -/
theorem Pass.preservesEvaluation (pass : Pass) (p : Program) (model : PassModel State)
    (initial : State) :
    model.eval (pass.run p).code initial = model.eval p.code initial :=
  cancelAdjacent_eval model pass p.code initial

private def flipWire (q : Nat) (bits : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val = q then !bits i else bits i

private theorem flipWire_twice (q : Nat) (bits : Fin n → Bool) :
    flipWire q (flipWire q bits) = bits := by
  funext i
  by_cases h : i.val = q <;> simp [flipWire, h]

private def controlsSet (cs : List Nat) (t : Nat) (bits : Fin n → Bool) : Bool :=
  cs.all fun c => if h : c < n ∧ c ≠ t then bits ⟨c, h.1⟩ else false

private def controlledFlip (cs : List Nat) (t : Nat) (bits : Fin n → Bool) : Fin n → Bool :=
  if controlsSet cs t bits then flipWire t bits else bits

private theorem controlledFlip_twice (cs : List Nat) (t : Nat) (bits : Fin n → Bool) :
    controlledFlip cs t (controlledFlip cs t bits) = bits := by
  have stable : controlsSet cs t (flipWire t bits) = controlsSet cs t bits := by
    unfold controlsSet
    apply List.all_congr rfl
    intro c
    by_cases h : c < n ∧ c ≠ t
    · simp [h, flipWire]
    · simp [h]
  cases h : controlsSet cs t bits <;> simp [controlledFlip, h, stable, flipWire_twice]

abbrev Amplitudes (n : Nat) (Coefficient : Type u) := (Fin n → Bool) → Coefficient

/-- X, CX and CCX reindex the amplitudes by flipping the target wire
    when all control bits are set. -/
def PassModel.amplitudes (other : Call → Amplitudes n Coefficient → Amplitudes n Coefficient) :
    PassModel (Amplitudes n Coefficient) where
  applyGate call state :=
    match call with
    | ⟨.x, [], [q]⟩ => state ∘ flipWire q
    | ⟨.cx, [], [c, t]⟩ => state ∘ controlledFlip [c] t
    | ⟨.ccx, [], [a, b, t]⟩ => state ∘ controlledFlip [a,b] t
    | _ => other call state
  x_twice q state := by
    funext bits
    change state (flipWire q (flipWire q bits)) = state bits
    rw [flipWire_twice]
  cx_twice c t state := by
    funext bits
    change state (controlledFlip [c] t (controlledFlip [c] t bits)) = state bits
    rw [controlledFlip_twice]
  ccx_twice a b t state := by
    funext bits
    change state (controlledFlip [a,b] t (controlledFlip [a,b] t bits)) = state bits
    rw [controlledFlip_twice]

theorem Pass.preservesAmplitudes (pass : Pass) (p : Program)
    (other : Call → Amplitudes p.qubits.length Coefficient → Amplitudes p.qubits.length Coefficient)
    (initial : Amplitudes p.qubits.length Coefficient) :
    (PassModel.amplitudes other).eval (pass.run p).code initial =
      (PassModel.amplitudes other).eval p.code initial :=
  pass.preservesEvaluation p (PassModel.amplitudes other) initial

/-- The pass changes only the gate list. -/
theorem Pass.interface (pass : Pass) (p : Program) :
    { (pass.run p) with code := p.code } = p := by
  cases p
  rfl

private theorem matching_needs (pass : Pass) (call : Call) (h : pass.matches call) :
    call.needs = [] := by
  obtain ⟨hg, ha, _⟩ := h
  cases pass <;> simp [Call.needs, hg, ha, Pass.cancelGate]

private theorem cancelStep_needs (pass : Pass) (call : Call) (suffix : List Call) :
    (pass.cancelStep call suffix).flatMap Call.needs = (call :: suffix).flatMap Call.needs := by
  cases suffix with
  | nil => rfl
  | cons next rest =>
    change (if pass.matches call ∧ call = next then rest else call :: next :: rest).flatMap Call.needs = _
    split
    · rename_i h
      obtain ⟨shape, rfl⟩ := h
      simp [matching_needs pass call shape]
    · rfl

private theorem cancelAdjacent_needs (pass : Pass) (code : List Call) :
    (pass.cancelAdjacent code).flatMap Call.needs = code.flatMap Call.needs := by
  induction code with
  | nil => rfl
  | cons call suffix ih =>
    change (pass.cancelStep call (pass.cancelAdjacent suffix)).flatMap Call.needs = _
    rw [cancelStep_needs]
    simp only [List.flatMap_cons, ih]

theorem Pass.preservesAssumptions (pass : Pass) (p : Program) :
    (pass.run p).assumptions = p.assumptions := by
  simp only [Pass.run, Program.assumptions, Program.needs, cancelAdjacent_needs]

end LLVQM.IR
