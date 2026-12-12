import LLVQM.Quantum
import LLVQM.IR.MathImports

/-! Exact justification of the gate-specific period reduction before binary64 rounding. -/
noncomputable section
namespace LLVQM.IR
open LLVQM.Quantum LLVQM.Quantum.Gates Function Matrix
open scoped Real

private theorem phase_period : Periodic phase (2 * π) := by
  intro x
  apply Subtype.ext
  ext i j
  cases i <;> cases j <;>
    simp [phase, phases, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

private theorem global_period {α : Type} [Fintype α] [DecidableEq α] :
    Periodic (globalPhase (α := α)) (2 * π) := by
  intro x
  apply Subtype.ext
  simp [globalPhase, phases, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

private theorem rz_period : Periodic rz (4 * π) := by
  intro x
  have a : (x + 4 * π) / 2 = x / 2 + 2 * π := by ring
  have b : -(x + 4 * π) / 2 = -x / 2 - 2 * π := by ring
  apply Subtype.ext
  simp only [rz, phases, a, b]
  ext i j
  cases i <;> cases j <;> simp [add_mul, sub_mul, Complex.exp_add,
    Complex.exp_sub, Complex.exp_two_pi_mul_I]

private theorem rx_period : Periodic rx (4 * π) := by
  intro x
  rw [rx, rz_period x, rx]

private theorem ry_sign (x : ℝ) : (ry (x + 2 * π)).val = -(ry x).val := by
  have a : (x + 2 * π) / 2 = x / 2 + π := by ring
  ext i j
  cases i <;> cases j <;> simp [ry, realGate, a, Real.sin_add_pi, Real.cos_add_pi]

private theorem ry_period : Periodic ry (4 * π) := by
  intro x
  apply Subtype.ext
  rw [show x + 4 * π = x + 2 * π + 2 * π by ring, ry_sign, ry_sign, neg_neg]

private def legacyU (a b c : ℝ) : Unitary Bool :=
  globalPhase (-(a + b + c) / 2) * u a b c

private theorem legacy_theta (b c : ℝ) : Periodic (fun a => legacyU a b c) (2 * π) := by
  intro a
  have sign (x : ℝ) : (globalPhase (α := Bool) (x - π)).val = -(globalPhase x).val := by
    ext i j
    cases i <;> cases j <;> simp [globalPhase, phases, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg]
  have shift : -(a + 2 * π + b + c) / 2 = -(a + b + c) / 2 - π := by ring
  apply Subtype.ext
  simp only [legacyU, u, Submonoid.coe_mul, shift, sign, ry_sign, mul_neg, neg_mul, neg_neg]

private theorem phase_four (x : ℝ) : phase (x + 4 * π) = phase x := by
  rw [show x + 4 * π = x + 2 * π + 2 * π by ring, phase_period _, phase_period x]

private theorem legacy_phi (a c : ℝ) : Periodic (fun b => legacyU a b c) (4 * π) := by
  intro b
  have shift : -(a + (b + 4 * π) + c) / 2 = -(a + b + c) / 2 - 2 * π := by ring
  simp only [legacyU, u, shift, global_period.sub_eq, phase_four]

private theorem legacy_lambda (a b : ℝ) : Periodic (legacyU a b) (4 * π) := by
  intro c
  have shift : -(a + b + (c + 4 * π)) / 2 = -(a + b + c) / 2 - 2 * π := by ring
  simp only [legacyU, u, shift, global_period.sub_eq, phase_four]

private def original (x : ℝ × ℚ) : ℝ := x.1 + (x.2 : ℝ) * π
private def reduced (g : Gate) (i : ℕ) (x : ℝ × ℚ) : ℝ :=
  x.1 + (reducePi g i x.2 : ℝ) * π

private theorem adjust {α : Type} (args : List (ℝ × ℚ)) (g : Gate) (i : ℕ)
    (f : ℝ → α) (h : Periodic f ((piPeriod g i : ℝ) * π)) :
    f ((args.mapIdx (reduced g))[i]?.getD 0) = f ((args.map original)[i]?.getD 0) := by
  rw [List.getElem?_mapIdx, List.getElem?_map]
  cases args[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.getD_some, reduced, original, reducePi]
    generalize (if x.2 < 0 then _ else _ : ℤ) = z
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
    convert h.sub_int_mul_eq (x := x.1 + (x.2 : ℝ) * π) z using 2
    ring

private theorem legacy_adjust (args : List (ℝ × ℚ)) :
    let y := fun i => (args.mapIdx (reduced .u3))[i]?.getD 0
    let x := fun i => (args.map original)[i]?.getD 0
    legacyU (y 0) (y 1) (y 2) = legacyU (x 0) (x 1) (x 2) := by
  intro y x
  exact (adjust args .u3 0 (fun t => legacyU t (y 1) (y 2))
    (by simpa [piPeriod] using legacy_theta (y 1) (y 2))).trans <|
      (adjust args .u3 1 (fun t => legacyU (x 0) t (y 2))
        (by simpa [piPeriod] using legacy_phi (x 0) (y 2))).trans <|
          adjust args .u3 2 (legacyU (x 0) (x 1))
            (by simpa [piPeriod] using legacy_lambda (x 0) (x 1))

set_option maxHeartbeats 800000 in
/-- Reducing the exact π coefficients preserves the full addressed gate,
    for arbitrary radian offsets. Rounding to binary64 happens afterwards. -/
theorem gate_reducePi (n : ℕ) (g : Gate) (args : List (ℝ × ℚ)) (qs : List ℕ) :
    Quantum.gate n g (args.mapIdx fun i x => x.1 + (reducePi g i x.2 : ℝ) * π) qs =
      Quantum.gate n g (args.map fun x => x.1 + (x.2 : ℝ) * π) qs := by
  change Quantum.gate n g (args.mapIdx (reduced g)) qs = Quantum.gate n g (args.map original) qs
  cases g <;> simp only [Quantum.gate]
  case rx => rw [adjust args .rx 0 rx (by simpa [piPeriod] using rx_period)]
  case ry => rw [adjust args .ry 0 ry (by simpa [piPeriod] using ry_period)]
  case rz => rw [adjust args .rz 0 rz (by simpa [piPeriod] using rz_period)]
  case crx => rw [adjust args .crx 0 rx (by simpa [piPeriod] using rx_period)]
  case cry => rw [adjust args .cry 0 ry (by simpa [piPeriod] using ry_period)]
  case crz => rw [adjust args .crz 0 rz (by simpa [piPeriod] using rz_period)]
  case p => rw [adjust args .p 0 phase (by simpa [piPeriod] using phase_period)]
  case cp => rw [adjust args .cp 0 phase (by simpa [piPeriod] using phase_period)]
  case gphase =>
    rw [adjust args .gphase 0 (globalPhase (α := Basis n))
      (by simpa [piPeriod] using global_period (α := Basis n))]
  case u =>
    unfold u
    rw [adjust args .u 0 ry (by simpa [piPeriod] using ry_period),
        adjust args .u 1 phase (by simpa [piPeriod] using phase_period),
        adjust args .u 2 phase (by simpa [piPeriod] using phase_period)]
  case cu =>
    unfold u
    rw [adjust args .cu 0 ry (by simpa [piPeriod] using ry_period),
        adjust args .cu 1 phase (by simpa [piPeriod] using phase_period),
        adjust args .cu 2 phase (by simpa [piPeriod] using phase_period),
        adjust args .cu 3 (globalPhase (α := Bool))
          (by simpa [piPeriod] using global_period (α := Bool))]
  case u3 =>
    exact congrArg (onWire n qs.dropLast (qs.getLast?.getD 0)) (legacy_adjust args)

end LLVQM.IR
