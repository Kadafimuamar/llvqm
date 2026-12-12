import LLVQM.IR.Passes

namespace LLVQM.IR

/-- Interpret gates as state transformations. Applying X twice on the same
    wire must leave every state unchanged. -/
structure PassModel (State : Type u) where
  applyGate : Call → State → State
  x_twice : ∀ q s, applyGate ⟨.x, [], [q]⟩ (applyGate ⟨.x, [], [q]⟩ s) = s

def PassModel.eval (model : PassModel State) (code : List Call) (initial : State) : State :=
  code.foldl (fun s c => model.applyGate c s) initial

private theorem cancelXStep_eval (model : PassModel State) (call : Call) (suffix : List Call)
    (initial : State) :
    model.eval (cancelXStep call suffix) initial = model.eval (call :: suffix) initial := by
  unfold cancelXStep
  split
  next q r rest =>
    split
    · rename_i h
      subst r
      change model.eval rest initial =
        model.eval rest (model.applyGate _ (model.applyGate _ initial))
      rw [model.x_twice]
    · rfl
  next => rfl

theorem cancelAdjacentX_eval (model : PassModel State) (code : List Call) (initial : State) :
    model.eval (cancelAdjacentX code) initial = model.eval code initial := by
  induction code generalizing initial with
  | nil => rfl
  | cons call suffix ih =>
    change model.eval (cancelXStep call (cancelAdjacentX suffix)) initial = _
    rw [cancelXStep_eval]
    exact ih (model.applyGate call initial)

/-- Every standard pass must preserve evaluation in any model of the gate law. -/
theorem Pass.preservesEvaluation (pass : Pass) (p : Program) (model : PassModel State)
    (initial : State) :
    model.eval (pass.run p).code initial = model.eval p.code initial := by
  cases pass
  exact cancelAdjacentX_eval model p.code initial

private def flipWire (q : Nat) (bits : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val = q then !bits i else bits i

private theorem flipWire_twice (q : Nat) (bits : Fin n → Bool) :
    flipWire q (flipWire q bits) = bits := by
  funext i
  by_cases h : i.val = q <;> simp [flipWire, h]

abbrev Amplitudes (n : Nat) (Coefficient : Type u) := (Fin n → Bool) → Coefficient

/-- On amplitudes, X permutes the basis by flipping its wire. The other gate
    operators can be arbitrary, including operators with global phase. -/
def PassModel.amplitudes (other : Call → Amplitudes n Coefficient → Amplitudes n Coefficient) :
    PassModel (Amplitudes n Coefficient) where
  applyGate call state :=
    match call with
    | ⟨.x, [], [q]⟩ => state ∘ flipWire q
    | _ => other call state
  x_twice q state := by
    funext bits
    change state (flipWire q (flipWire q bits)) = state bits
    rw [flipWire_twice]

theorem Pass.preservesAmplitudes (pass : Pass) (p : Program)
    (other : Call → Amplitudes p.qubits.length Coefficient → Amplitudes p.qubits.length Coefficient)
    (initial : Amplitudes p.qubits.length Coefficient) :
    (PassModel.amplitudes other).eval (pass.run p).code initial =
      (PassModel.amplitudes other).eval p.code initial :=
  pass.preservesEvaluation p (PassModel.amplitudes other) initial

/-- The pass changes only the gate list. -/
theorem Pass.interface (pass : Pass) (p : Program) :
    { (pass.run p) with code := p.code } = p := by
  cases pass
  cases p
  rfl

private theorem cancelXStep_needs (call : Call) (suffix : List Call) :
    (cancelXStep call suffix).flatMap Call.needs = (call :: suffix).flatMap Call.needs := by
  unfold cancelXStep
  split
  next => split <;> rfl
  next => rfl

private theorem cancelAdjacentX_needs (code : List Call) :
    (cancelAdjacentX code).flatMap Call.needs = code.flatMap Call.needs := by
  induction code with
  | nil => rfl
  | cons call suffix ih =>
    change (cancelXStep call (cancelAdjacentX suffix)).flatMap Call.needs = _
    rw [cancelXStep_needs]
    simp only [List.flatMap_cons, ih]

theorem Pass.preservesAssumptions (pass : Pass) (p : Program) :
    (pass.run p).assumptions = p.assumptions := by
  cases pass
  simp only [Pass.run, Program.assumptions, Program.needs, cancelAdjacentX_needs]

end LLVQM.IR
