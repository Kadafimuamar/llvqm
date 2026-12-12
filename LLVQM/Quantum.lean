import LLVQM
import LLVQM.Quantum.Bell

/-! Exact, noncomputable denotation of LLVQM programs. A program starts at
|0…0⟩, forks at measurements, and returns a distribution on classical lists.
Visible measurement outcomes are retained even when later bits overwrite them. -/
noncomputable section
namespace LLVQM.Quantum

open scoped Real
open Gates

/-- Interpret the stored binary64 parameter as a dyadic real. Program
validation rules out infinities and NaNs. Symbolic angles use `gate` directly. -/
def angle (x : Float) : ℝ :=
  match x.toModel.unpack with
  | .finite sign mantissa exponent _ =>
    let value := (mantissa : ℝ) * (2 : ℝ) ^ exponent
    if sign = .negative then -value else value
  | _ => 0

/-- Gate denotation with exact real parameters. The last wire is the target
of a controlled single-qubit gate. Arity is checked by LLVQM.Program. -/
def gate (n : ℕ) (g : Gate) (args : List ℝ) (qs : List ℕ) : Unitary (Basis n) :=
  let θ := args[0]?.getD 0
  let φ := args[1]?.getD 0
  let lam := args[2]?.getD 0
  let target := qs.getLast?.getD 0
  let lift := onWire n qs.dropLast target
  match g with
  | .id => 1
  | .x | .cx | .ccx => lift x
  | .y | .cy => lift (phase (π/2) * x * phase (-π/2))
  | .z | .cz => lift (phase π)
  | .h | .ch => lift hadamard
  | .s => lift (phase (π/2))
  | .sdg => lift (phase (-π/2))
  | .t => lift (phase (π/4))
  | .tdg => lift (phase (-π/4))
  | .sx => lift (hadamard * phase (π/2) * hadamard)
  | .rx | .crx => lift (rx θ)
  | .ry | .cry => lift (ry θ)
  | .rz | .crz => lift (rz θ)
  | .p | .cp => lift (phase θ)
  | .u => lift (u θ φ lam)
  | .u3 => lift (globalPhase (-(θ + φ + lam)/2) * u θ φ lam)
  | .cu => lift (globalPhase (args[3]?.getD 0) * u θ φ lam)
  | .gphase => globalPhase θ
  | .swap | .cswap => Gates.swap n qs.dropLast.dropLast (qs.dropLast.getLast?.getD 0) target

variable {n : ℕ}

def applyOp (ρ : Positive (Basis n)) : Operation → Positive (Basis n)
  | .gate g args qs => (Channel.ofUnitary (gate n g (args.map angle) qs)).evolve ρ
  | .reset q => (reset n q).evolve ρ
  | .barrier _ => ρ

@[simp] theorem weight_applyOp (ρ : Positive (Basis n)) (op : Operation) :
    (applyOp ρ op).weight = ρ.weight := by
  cases op <;> simp [applyOp]

@[simp] theorem weight_arm (ρ : Positive (Basis n)) (ops : List Operation) :
    (ops.foldl applyOp ρ).weight = ρ.weight := by
  induction ops generalizing ρ with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, ih, weight_applyOp]

/-- A classical memory paired with a possibly unnormalized quantum state. -/
structure Path (n : ℕ) where
  state : Positive (Basis n)
  bits : ℕ → Bool

def Path.observe (s : Path n) (q r : ℕ) (b : Bool) : Path n :=
  ⟨(measure (bitAt q)).outcome s.state b, fun i => if i = r then b else s.bits i⟩

def Path.step (s : Path n) : Instruction → List (Path n)
  | .op op => [{ s with state := applyOp s.state op }]
  | .measure q r => [s.observe q r false, s.observe q r true]
  | .branch r yes no => [{ s with state := (if s.bits r then yes else no).foldl applyOp s.state }]

def mass (paths : List (Path n)) : ℝ := (paths.map fun s => s.state.weight).sum

@[simp] theorem mass_step (s : Path n) (i : Instruction) : mass (s.step i) = s.state.weight := by
  cases i with
  | op op => simp [mass, Path.step]
  | branch r yes no => simp [mass, Path.step]
  | measure q r =>
    have h := (measure (bitAt q)).outcome_sum s.state
    rw [Fintype.sum_bool, add_comm] at h
    simpa [mass, Path.step, Path.observe] using h

def advance (paths : List (Path n)) (i : Instruction) : List (Path n) :=
  paths.flatMap fun s => s.step i

@[simp] theorem mass_advance (paths : List (Path n)) (i : Instruction) :
    mass (advance paths i) = mass paths := by
  induction paths with
  | nil => simp [mass, advance]
  | cons s rest ih =>
    change mass (s.step i ++ advance rest i) = _
    have add (a b : List (Path n)) : mass (a ++ b) = mass a + mass b := by
      simp [mass]
    rw [add, mass_step, ih]
    simp [mass]

theorem mass_execute (paths : List (Path n)) (code : List Instruction) :
    mass (code.foldl advance paths) = mass paths := by
  induction code generalizing paths with
  | nil => rfl
  | cons i code ih => rw [List.foldl_cons, ih, mass_advance]

def execute (c : Circuit) (ρ : Density (Basis c.qubits)) : List (Path c.qubits) :=
  c.code.foldl advance [⟨ρ.toPositive, fun _ => false⟩]

theorem execute_normalized (c : Circuit) (ρ : Density (Basis c.qubits)) :
    mass (execute c ρ) = 1 := by
  rw [execute, mass_execute]
  simp [mass]

def run (p : Program) : List (Path p.circuit.qubits) :=
  execute p.circuit (Pure.basis (fun _ => false)).density

@[simp] theorem run_normalized (p : Program) : mass (run p) = 1 :=
  execute_normalized _ _

/-- Combine paths with the same observable output, including repeated
addresses, discarded outcomes and overwritten measurement slots. -/
def readout (outputs : List ℕ) (paths : List (Path n)) (out : List Bool) : ℝ :=
  (paths.map fun s => if outputs.map s.bits = out then s.state.weight else 0).sum

def probability (p : Program) (out : List Bool) : ℝ :=
  readout p.circuit.outputs (run p) out

theorem probability_nonneg (p : Program) (out : List Bool) : 0 ≤ probability p out := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact s.state.weight_nonneg
  · exact le_rfl

theorem probability_le_one (p : Program) (out : List Bool) : probability p out ≤ 1 := by
  rw [← run_normalized p]
  unfold probability readout mass
  induction run p with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add _ ih
    split
    · exact le_rfl
    · exact s.state.weight_nonneg

/-- The distribution on classical output words has total mass one. The
finite domain accounts for the output length even for empty readout. -/
theorem probability_sum (p : Program) :
    ∑ word : Fin p.circuit.outputs.length → Bool, probability p (List.ofFn word) = 1 := by
  rw [← run_normalized p]
  unfold probability readout mass
  induction run p with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    let actual := p.circuit.outputs.map s.bits
    let w : Fin p.circuit.outputs.length → Bool :=
      fun i => actual.get ⟨i.val, by simp [actual]⟩
    have hw : List.ofFn w = actual := by
      apply List.ext_getElem
      · simp [actual]
      · intro i h₁ h₂
        simp [w]
    change (∑ word, if actual = List.ofFn word then _ else _) = _
    simp_rw [← hw, List.ofFn_injective.eq_iff]
    simp

/-- The structured QIR round trip preserves every observable probability. -/
theorem qir_probability (p : Program) (out : List Bool) :
    (QIR.encode p).lower.map (fun q => probability q out) = .ok (probability p out) := by
  rw [QIR.lower_encode]
  rfl

theorem ir_probability (m : IR.Module) (bindings : IR.Bindings) (out : List Bool) :
    (m.toQIR bindings >>= QIR.Module.lower).map (fun p => probability p out) =
      (m.lower bindings).map (fun p => probability p out) := by
  rw [m.lower_toQIR]

namespace Bell

def circuit : Circuit :=
  ⟨2, 2, [.op (.gate .h [] [0]), .op (.gate .cx [] [0, 1]),
          .measure 0 0, .measure 1 1], [0, 1]⟩

def program : Program := ⟨circuit, by rfl⟩

/-- Exact distribution for the complete LLVQM Bell circuit, from the
zero-state preparation through the classical readout. -/
theorem distribution (a b : Bool) :
    readout circuit.outputs (execute circuit (Pure.basis (fun _ => false)).density) [a, b] =
      if a = b then 1/2 else 0 := by
  let initial : Path 2 := ⟨prepared, fun _ => false⟩
  let path := fun i j => (initial.observe 0 0 i).observe 1 1 j
  change readout [0, 1]
    [path false false, path false true, path true false, path true true] [a, b] = _
  cases a <;> cases b <;> simp [readout, path, initial, Path.observe, joint]

theorem program_probability (a b : Bool) :
    probability program [a, b] = if a = b then 1/2 else 0 :=
  distribution a b

theorem qir_distribution (a b : Bool) :
    (QIR.encode program).lower.map (fun p => probability p [a, b]) =
      .ok (if a = b then 1/2 else 0) := by
  rw [qir_probability, program_probability]

end Bell

end LLVQM.Quantum
