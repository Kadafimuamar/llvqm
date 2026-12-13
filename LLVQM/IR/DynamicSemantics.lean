import LLVQM.IR.Agreement

noncomputable section
namespace LLVQM.IR.Dynamic

open LLVQM.Quantum
open scoped Real

variable {n : ℕ}

/-- Interpret an exact call with the same addressed unitary as the static IR. -/
def unitary (θ : String → ℝ) (n : ℕ) (c : Call) : Unitary (Basis n) :=
  Quantum.gate n c.gate (c.args.map (fun a => angleValue θ (normalize a))) c.wires

theorem unitary_matrix (θ : String → ℝ) (n : ℕ) (c : Call) :
    (unitary θ n c).val = Exact.denote (standard θ) n c :=
  (Exact.call_eval_complex θ n c).symm

def Action.evolve (θ : String → ℝ) (ρ : Positive (Basis n)) :
    Action Call Nat → Positive (Basis n)
  | .gate c => (Channel.ofUnitary (unitary θ n c)).evolve ρ
  | .reset q => (Quantum.reset n q).evolve ρ
  | .barrier _ => ρ

@[simp] theorem Action.weight_evolve (θ : String → ℝ) (ρ : Positive (Basis n))
    (op : Action Call Nat) : (op.evolve θ ρ).weight = ρ.weight := by
  cases op <;> simp [Action.evolve]

private theorem weight_arm (θ : String → ℝ) (ρ : Positive (Basis n))
    (ops : List (Action Call Nat)) :
    (ops.foldl (fun state op => op.evolve θ state) ρ).weight = ρ.weight := by
  induction ops generalizing ρ with
  | nil => rfl
  | cons op rest ih => simp [List.foldl_cons, ih]

private def step (θ : String → ℝ) (index : Nat) (path : Path n) :
    Instruction Call Nat → List (Path n)
  | .action op => [{ path with state := op.evolve θ path.state }]
  | .measure q => path.step (.measure q index)
  | .branch r yes no =>
    let arm := if path.bits r then yes else no
    let state := arm.foldl (fun state op => op.evolve θ state) path.state
    [{ path with state }]

private theorem mass_step (θ : String → ℝ) (index : Nat) (path : Path n)
    (inst : Instruction Call Nat) :
    mass (step θ index path inst) = path.state.weight := by
  cases inst with
  | action op => simp [step, mass]
  | measure q => exact Quantum.mass_step path (.measure q index)
  | branch r yes no => simp [step, mass, weight_arm]

private theorem mass_advance (θ : String → ℝ) (index : Nat) (paths : List (Path n))
    (inst : Instruction Call Nat) :
    mass (paths.flatMap (fun path => step θ index path inst)) = mass paths := by
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    simpa only [List.flatMap_cons, mass, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using congrArg₂ (· + ·) (mass_step θ index path inst) ih

private def advance (θ : String → ℝ) (state : List (Path n) × Nat) (inst : Instruction Call Nat) :
    List (Path n) × Nat :=
  (state.1.flatMap (fun path => step θ state.2 path inst),
    state.2 + if inst matches .measure _ then 1 else 0)

/-- Interpret the exact angles in the standard complex model, collapse at each
    measurement, and run the arm selected by that path's classical result. -/
def execute (m : Module) (_ : m.program.header.Standard) (θ : String → ℝ)
    (ρ : Density (Basis m.program.header.qubits.length)) :
    List (Path m.program.header.qubits.length) :=
  (m.program.code.foldl (advance θ) ([⟨ρ.toPositive, fun _ => false⟩], 0)).1

private theorem mass_fold (θ : String → ℝ) (code : List (Instruction Call Nat))
    (state : List (Path n) × Nat) :
    mass (code.foldl (advance θ) state).1 = mass state.1 := by
  induction code generalizing state with
  | nil => rfl
  | cons inst rest ih => simp only [List.foldl_cons, ih, advance, mass_advance]

theorem execute_normalized (m : Module) (standard : m.program.header.Standard) (θ : String → ℝ)
    (ρ : Density (Basis m.program.header.qubits.length)) : mass (execute m standard θ ρ) = 1 := by
  rw [execute, mass_fold]
  simp [mass]

/-- The unnormalized state for an ordered public output. Its trace is the
    probability of that output; unrecorded branches are summed. -/
def outputState (outputs : List Nat) (paths : List (Path n)) (word : List Bool) :
    Matrix (Basis n) (Basis n) ℂ :=
  ((paths.filter (fun path => outputs.map path.bits == word)).map (·.state.matrix)).sum

def observe (m : Module) (standard : m.program.header.Standard) (θ : String → ℝ)
    (ρ : Density (Basis m.program.header.qubits.length))
    (word : List Bool) : Matrix (Basis m.program.header.qubits.length)
      (Basis m.program.header.qubits.length) ℂ :=
  outputState m.program.publicSlots (execute m standard θ ρ) word

private abbrev PathList (n : Nat) := List (Path n)

/-- QIR conversion preserves all paths, and thus both the density states
    and ordered readouts, at the binary64 machine boundary. -/
theorem qir_paths (m : Module) (bindings : Bindings) :
    (m.toQIR bindings >>= QIR.Module.lower).map (fun p => (⟨p.circuit.qubits, Quantum.run p⟩ :
      Sigma PathList)) = (m.lower bindings).map (fun p => ⟨p.circuit.qubits, Quantum.run p⟩) := by
  rw [m.lower_toQIR]

end LLVQM.IR.Dynamic
