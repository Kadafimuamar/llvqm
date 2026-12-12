module

public import LLVQM.Quantum.Measurement

/-! Unitary generators, wire addressing, and reset. The computational basis
is a function from physical wire addresses to bits, so no endian conversion
is needed when a gate selects a target wire. -/
@[expose] public section
noncomputable section
namespace LLVQM.Quantum
open Matrix
open scoped Real

abbrev Basis (n : ℕ) := Fin n → Bool
abbrev Register (n : ℕ) := Hilbert (Basis n)

namespace Gates

/-- A real orthogonal 2×2 matrix interpreted on one complex qubit. -/
def realGate (a b c d : ℝ)
    (h₀ : c*c + a*a = 1) (h₁ : d*d + b*b = 1) (h : c*d + a*b = 0) :
    Unitary Bool := by
  let M : Op Bool := Matrix.of fun i j =>
    if i then (if j then d else c : ℝ) else (if j then b else a : ℝ)
  refine ⟨M, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have h' : d*c + b*a = 0 := by rw [mul_comm d, mul_comm b, h]
  rw [star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  cases i <;> cases j <;>
    simp [M, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, h₀, h₁, h, h']

def x : Unitary Bool := realGate 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)

def hadamard : Unitary Bool := by
  let r := Real.sqrt (1/2)
  have h : r*r = 1/2 := by rw [← sq]; exact Real.sq_sqrt (by norm_num)
  exact realGate r r r (-r) (by linarith) (by linarith) (by ring)

def ry (θ : ℝ) : Unitary Bool := by
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  exact realGate (Real.cos (θ/2)) (-Real.sin (θ/2)) (Real.sin (θ/2)) (Real.cos (θ/2))
    (by linarith) (by linarith) (by ring)

def phases {α : Type} [Fintype α] [DecidableEq α] (θ : α → ℝ) : Unitary α := by
  refine ⟨diagonal (fun i => Complex.exp (θ i * Complex.I)), Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]
  funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I,
    Complex.ofReal_one, one_pow, Pi.one_apply]

def globalPhase {α : Type} [Fintype α] [DecidableEq α] (θ : ℝ) : Unitary α :=
  phases fun _ => θ

def phase (θ : ℝ) : Unitary Bool := phases fun b => if b then θ else 0

def rz (θ : ℝ) : Unitary Bool := phases fun b => if b then θ / 2 else -θ / 2

def rx (θ : ℝ) : Unitary Bool := hadamard * rz θ * hadamard

def u (θ φ lam : ℝ) : Unitary Bool := phase φ * ry θ * phase lam

theorem hadamard_sq : hadamard.val * hadamard.val = 1 := by
  have h : hadamard.valᴴ = hadamard.val := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [hadamard, realGate]
  simpa only [h] using adjoint_mul hadamard

variable {n : ℕ}

/-- A separate unitary on each two-dimensional subspace selected by
the other wires. This also handles entangled inputs and arbitrary controls. -/
def multiplex (target : Fin n)
    (U : ({i : Fin n // i ≠ target} → Bool) → Unitary Bool) : Unitary (Basis n) := by
  let split := Equiv.funSplitAt target Bool
  let M := blockDiagonal (fun rest => (U rest).val)
  refine ⟨M.submatrix split split, Matrix.submatrix_equiv_mem_unitary.mpr ?_⟩
  apply Matrix.mem_unitaryGroup_iff'.mpr
  unfold M
  rw [star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp_rw [adjoint_mul]
  exact blockDiagonal_one

/-- Valid LLVQM programs have distinct, in-range addresses. For totality
an absent target acts as the identity and an absent control reads false. -/
def onWire (n : ℕ) (controls : List ℕ) (target : ℕ) (U : Unitary Bool) :
    Unitary (Basis n) :=
  if ht : target < n then
    multiplex ⟨target, ht⟩ fun rest =>
      let enabled := controls.all fun q =>
        if h : q < n ∧ q ≠ target then rest ⟨⟨q, h.1⟩, fun e => h.2 (congrArg Fin.val e)⟩
        else false
      if enabled then U else 1
  else 1

/-- Fredkin when the control list has one element, SWAP when it is empty. -/
def swap (n : ℕ) (controls : List ℕ) (a b : ℕ) : Unitary (Basis n) :=
  let ab := onWire n (a :: controls) b x
  ab * onWire n (b :: controls) a x * ab

end Gates

/-- Read one wire in a computational basis label. -/
def bitAt {n : ℕ} (q : ℕ) (i : Basis n) : Bool := if h : q < n then i ⟨q, h⟩ else false

/-- Measure without exposing the outcome and flip exactly the one branch. -/
def reset (n q : ℕ) : Channel (Basis n) Bool :=
  corrected (bitAt q) (fun b => if b then Gates.onWire n [] q Gates.x else 1)

open Gates in
private theorem reset_support {n q : ℕ} (hq : q < n) (b : Bool) :
    projector (bitAt q) true * (reset n q).kraus b = 0 := by
  cases b with
  | false =>
    change projector (bitAt q) true * ((1 : Op (Basis n)) * projector (bitAt q) false) = 0
    rw [one_mul, projector, projector, diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    cases h : bitAt q i <;> simp [diagonal_apply, h]
  | true =>
    change projector (bitAt q) true * ((onWire n [] q x).val * projector (bitAt q) true) = 0
    apply Matrix.ext
    intro i j
    rw [projector, diagonal_mul, mul_diagonal]
    cases hi : i ⟨q, hq⟩ <;> cases hj : j ⟨q, hq⟩ <;>
      simp [bitAt, hq, hi, hj, onWire, multiplex, Matrix.blockDiagonal_apply,
        Equiv.funSplitAt, x, realGate]

/-- For every density matrix, even one entangled with the other wires,
reading a freshly reset wire yields zero with probability one. -/
theorem reset_zero {n q : ℕ} (hq : q < n) (ρ : Density (Basis n)) :
    (measure (bitAt q)).probability ((reset n q).apply ρ) false = 1 := by
  let σ := (reset n q).apply ρ
  have support : projector (bitAt q) true * σ.matrix = 0 := by
    change projector (bitAt q) true *
      (∑ b, (reset n q).kraus b * ρ.matrix * ((reset n q).kraus b)ᴴ) = 0
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun b _ => by simp only [← mul_assoc, reset_support hq, zero_mul]
  have zero : (measure (bitAt q)).probability σ true = 0 := by
    simp only [Channel.probability, Channel.outcome, Positive.weight, measure_kraus, support,
      zero_mul, trace_zero, Complex.zero_re]
  have total := (measure (bitAt q)).probability_sum σ
  rwa [Fintype.sum_bool, zero, zero_add] at total

end LLVQM.Quantum
