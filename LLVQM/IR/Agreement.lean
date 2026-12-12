import LLVQM.IR.Gates

noncomputable section
namespace LLVQM.IR.Exact
open LLVQM.Quantum Matrix Complex
open scoped Real

variable (θ : String → ℝ)

theorem spin_spec (a : Affine) : spin (standard θ) a = halfExp (angleValue θ a) := rfl

theorem spin_double (a : Affine) :
    spin (standard θ) (a+a) = exp (↑(angleValue θ a) * I) := by
  rw [spin_spec, halfExp, map_add, add_self_div_two]

theorem turn_spec (a : Affine) : turn (standard θ) a = (Gates.phase (angleValue θ a)).val := by
  unfold turn phases Gates.phase Gates.phases
  congr 1
  funext i
  cases i
  · simp [spin_spec]
  · exact spin_double θ a

theorem rz_spec (a : Affine) : rz (standard θ) a = (Gates.rz (angleValue θ a)).val := by
  unfold rz phases Gates.rz Gates.phases
  congr 1
  funext i
  cases i <;> simp [spin_spec, halfExp, neg_div]

theorem global_spec {α : Type} [DecidableEq α] [Fintype α] (a : Affine) :
    global (α := α) (standard θ) a = (Gates.globalPhase (angleValue θ a)).val := by
  unfold global phases Gates.globalPhase Gates.phases
  congr 1
  funext i
  exact spin_double θ a

theorem h_spec : h (standard θ).h = Gates.hadamard.val := by
  ext i j
  cases i <;> cases j <;> simp [h,twoByTwo,standard,Gates.hadamard,Gates.realGate]

theorem x_spec : x = Gates.x.val := by
  ext i j
  cases i <;> cases j <;> simp [x,twoByTwo,Gates.x,Gates.realGate]

theorem z_spec : z = (Gates.phase π).val := by
  ext i j
  cases i <;> cases j <;>
    simp [z, twoByTwo, Gates.phase, Gates.phases, exp_pi_mul_I]

theorem spin_i : spin (standard θ) (piAngle 1) = I := by
  rw [spin_spec,piAngle_eval,halfExp]
  norm_num [exp_pi_div_two_mul_I]

theorem cos_spec (a : Affine) :
    cosine (standard θ) a = ↑(Real.cos (angleValue θ a / 2)) := by
  rw [cosine, spin_spec, spin_spec, map_neg, halfExp, halfExp, neg_div, ofReal_neg,
    ofReal_cos, Complex.cos, div_eq_mul_inv]
  rfl

theorem sin_spec (a : Affine) :
    sine (standard θ) a = ↑(Real.sin (angleValue θ a / 2)) := by
  rw [sine, spin_i, spin_spec, spin_spec, map_neg, halfExp, halfExp, neg_div, ofReal_neg,
    ofReal_sin, Complex.sin, div_eq_mul_inv]
  rfl

theorem ry_spec (a : Affine) : ry (standard θ) a = (Gates.ry (angleValue θ a)).val := by
  rw [ry, cos_spec, sin_spec]
  ext i j
  cases i <;> cases j <;> simp [twoByTwo, Gates.ry, Gates.realGate]

theorem rx_spec (a : Affine) : rx (standard θ) a = (Gates.rx (angleValue θ a)).val := by
  rw [rx, h_spec, rz_spec]
  rfl

theorem u_spec (a b c : Affine) :
    u (standard θ) a b c = (Gates.u (angleValue θ a) (angleValue θ b) (angleValue θ c)).val := by
  rw [u, turn_spec, ry_spec, turn_spec]
  rfl

theorem wire_spec (n : ℕ) (cs : List ℕ) (t : ℕ) (v : Unitary Bool) :
    wire n cs t v.val = (Gates.onWire n cs t v).val := by
  unfold wire Gates.onWire
  split
  · unfold Gates.multiplex
    dsimp only
    congr 2
    funext i
    split <;> rfl
  · rfl

theorem swap_spec (n : ℕ) (cs : List ℕ) (a b : ℕ) :
    swap n cs a b = (Gates.swap n cs a b).val := by
  unfold swap
  rw [x_spec, wire_spec, wire_spec]
  rfl

private theorem mul_val {α : Type} [DecidableEq α] [Fintype α] (v w : Unitary α) :
    v.val * w.val = (v*w).val := rfl

private theorem at_eval (xs : List Affine) (i : ℕ) :
    (xs.map (angleValue θ))[i]?.getD 0 = angleValue θ (xs[i]?.getD 0) := by
  rw [List.getElem?_map]
  cases xs[i]? <;> simp

private theorem half_phase (a : Affine) :
    angleValue θ ((-1/2 : ℚ) • a) = -angleValue θ a / 2 := by
  rw [map_smul, Rat.smul_def]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- Equality of addressed matrices, including global phases, for every gate. -/
theorem gate_eval_complex (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    gate (standard θ) n g as qs =
      (Quantum.gate n g (as.map (angleValue θ)) qs).val := by
  have hs : angleValue θ (piAngle (1/2)) = π/2 := by rw [piAngle_eval]; norm_num; ring
  have hsd : angleValue θ (piAngle (-1/2)) = -π/2 := by rw [piAngle_eval]; norm_num; ring
  have ht : angleValue θ (piAngle (1/4)) = π/4 := by rw [piAngle_eval]; norm_num; ring
  have htd : angleValue θ (piAngle (-1/4)) = -π/4 := by rw [piAngle_eval]; norm_num; ring
  cases g <;> simp only [gate, Quantum.gate, at_eval, swap_spec, x_spec, z_spec, h_spec,
    turn_spec, rz_spec, rx_spec, ry_spec, u_spec, global_spec, mul_val, wire_spec,
    half_phase, map_add, hs, hsd, ht, htd]
  case id => rfl

theorem call_eval_complex (n : ℕ) (c : Call) :
    denote (standard θ) n c =
      (Quantum.gate n c.gate (c.args.map (fun a => angleValue θ (normalize a))) c.wires).val := by
  rw [denote, gate_eval_complex, List.map_map]
  rfl

theorem rz_two_pi : (Gates.rz (2*π)).val = -1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Gates.rz, Gates.phases, neg_div, neg_mul, exp_neg, exp_pi_mul_I]

theorem rz_four_pi : (Gates.rz (4*π)).val = 1 := by
  have p : 4*π/2 = 2*π := by ring
  ext i j
  cases i <;> cases j <;>
    simp [Gates.rz, Gates.phases, neg_div, neg_mul,
      p, exp_neg, exp_two_pi_mul_I]

theorem phase_two_pi : (Gates.phase (2*π)).val = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Gates.phase, Gates.phases, exp_two_pi_mul_I]

end LLVQM.IR.Exact
