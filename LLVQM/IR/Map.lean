import LLVQM.IR.Semantics

/-! Transport addressed gates along a homomorphism preserving their three
    coefficient sources. Used for both the group ring and the term category. -/
noncomputable section
namespace LLVQM.IR.Exact
open Matrix
variable {R S : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
variable (f : R →+* S) (d : Scalars R) (e : Scalars S)

theorem map_phases (spin_eq : ∀ a, f (spin d a) = spin e a)
    {α : Type} [DecidableEq α] [Fintype α] (a : α → Affine) :
    f.mapMatrix (phases d a) = phases e a := by
  ext i j
  change f (phases d a i j) = _
  by_cases he : i = j
  · subst j
    rw [phases, phases, diagonal_apply_eq, diagonal_apply_eq]
    exact spin_eq _
  · simp [phases, diagonal_apply_ne _ he]

omit [StarRing R] [StarRing S] in
theorem map_two (a b c v : R) :
    f.mapMatrix (twoByTwo a b c v) = twoByTwo (f a) (f b) (f c) (f v) := by
  ext i j
  cases i <;> cases j <;> rfl

omit [StarRing R] [StarRing S] in
theorem map_wire (n : ℕ) (cs : List ℕ) (t : ℕ) (v : Mat R) :
    f.mapMatrix (wire n cs t v) = wire n cs t (f.mapMatrix v) := by
  unfold wire
  split
  · ext i j
    change f ((_ : Matrix _ _ R) _ _) = _
    simp only [submatrix_apply, blockDiagonal_apply, apply_ite f, map_zero]
    have unit (a b : Bool) : f ((1 : Mat R) a b) = (1 : Mat S) a b :=
      congrArg (fun M : Mat S => M a b) (map_one f.mapMatrix)
    split_ifs <;> first | rfl | exact unit _ _
  · exact map_one _

set_option maxHeartbeats 900000 in
theorem map_gate (spin_eq : ∀ a, f (spin d a) = spin e a)
    (h_eq : f d.h = e.h) (half_eq : f d.half = e.half)
    (n : ℕ) (g : Gate) (as : List Affine) (qs : List ℕ) :
    f.mapMatrix (gate d n g as qs) = gate e n g as qs := by
  cases g <;> simp only [gate, swap, map_wire, map_mul, map_one, x, z, h, rx, ry, rz, turn,
    u, global, map_phases f d e spin_eq, map_two, map_zero, map_neg, h_eq, sine, cosine,
    map_add, map_sub, spin_eq, half_eq]

theorem map_circuit (spin_eq : ∀ a, f (spin d a) = spin e a)
    (h_eq : f d.h = e.h) (half_eq : f d.half = e.half) (n : ℕ) (cs : List Call) :
    f.mapMatrix (circuit d n cs) = circuit e n cs := by
  induction cs with
  | nil => exact map_one _
  | cons c cs ih =>
    rw [circuit, circuit, map_mul, ih, denote, denote, map_gate f d e spin_eq h_eq half_eq]

/-- Readout only uses a circuit matrix, addition and the involution.
    No probability interpretation is needed to transport it. -/
theorem map_readout (p : Program) (out : List Bool)
    (adjoint : ∀ x, f (star x) = star (f x))
    (matrix : f.mapMatrix (circuit d p.qubits.length p.code) =
      circuit e p.qubits.length p.code) :
    f (readoutWeight d p out).val = (readoutWeight e p out).val := by
  change f ((W R).subtype (∑ i, if observe p i = out then weight (amplitude d p i) else 0)) =
    (W S).subtype (∑ i, if observe p i = out then weight (amplitude e p i) else 0)
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · change f (star (amplitude d p i) * amplitude d p i) =
      star (amplitude e p i) * amplitude e p i
    have h : f (amplitude d p i) = amplitude e p i :=
      congrArg (fun M : Matrix (Quantum.Basis _) _ S => M i (fun _ => false)) matrix
    rw [map_mul, adjoint, h]
  · simp

end LLVQM.IR.Exact
