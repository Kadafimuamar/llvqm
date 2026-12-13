import LLVQM.IR.Algebra
import LLVQM.IR.Phase
import LLVQM.Quantum

noncomputable section
namespace LLVQM.IR
open Matrix LLVQM.Quantum
open scoped Real

structure Scalars (R : Type) [CommRing R] [StarRing R] where
  phase : Phase R
  h : R
  half : R

variable {R : Type} [CommRing R] [StarRing R]

def Scalars.supports (d : Scalars R) : Feature → Prop
  | .hadamard => HadamardLaw d.h
  | .phase => True -- d.phase already contains all character laws
  | .cyclotomic => d.phase.Cyclotomic
  | .half => 2 * d.half = 1 ∧ star d.half = d.half

def standard (θ : String → ℝ) : Scalars ℂ :=
  ⟨standardPhase θ, ↑(Real.sqrt (1/2)), (2:ℂ)⁻¹⟩

theorem standard_supports (θ : String → ℝ) (f : Feature) : (standard θ).supports f := by
  cases f with
  | phase => trivial
  | cyclotomic => exact standard_cyclotomic θ
  | half => simp [Scalars.supports, standard, star_inv₀]
  | hadamard =>
    constructor
    · simp [standard]
    · change 2 * (↑(Real.sqrt (1/2)) : ℂ) * ↑(Real.sqrt (1/2)) = 1
      rw [mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num

namespace Exact
abbrev Mat (R : Type) := Matrix Bool Bool R
def twoByTwo (a b c d : R) : Mat R :=
  Matrix.of fun i j => if i then (if j then d else c) else (if j then b else a)

def x : Mat R := twoByTwo 0 1 1 0
def z : Mat R := twoByTwo 1 0 0 (-1)
def h (r : R) := twoByTwo r r r (-r)

def spin (d : Scalars R) (a : Affine) : R := d.phase.u a

def phases {α : Type} [DecidableEq α] (d : Scalars R) (a : α → Affine) : Matrix α α R :=
  diagonal fun i => spin d (a i)

def turn (d : Scalars R) (a : Affine) : Mat R := phases d fun b => if b then a + a else 0
def rz (d : Scalars R) (a : Affine) : Mat R := phases d fun b => if b then a else -a
def rx (d : Scalars R) (a : Affine) : Mat R := h d.h * rz d a * h d.h
def global {α : Type} [DecidableEq α] (d : Scalars R) (a : Affine) : Matrix α α R :=
  phases d fun _ => a + a

def cosine (d : Scalars R) (a : Affine) : R :=
  (spin d a + spin d (-a)) * d.half
def sine (d : Scalars R) (a : Affine) : R :=
  (spin d (-a) - spin d a) * spin d (piAngle 1) * d.half
def ry (d : Scalars R) (a : Affine) : Mat R :=
  twoByTwo (cosine d a) (-sine d a) (sine d a) (cosine d a)

def u (d : Scalars R) (a b c : Affine) := turn d b * ry d a * turn d c

/-- OpenQASM's built-in U applies the half-angle phase to the LLQ U matrix.
The identity holds for the complete matrix, including its global phase. -/
theorem openQASM_U (d : Scalars R) (theta phi lam : Affine) :
    global d ((1/2 : ℚ) • theta) * u d theta phi lam =
      spin d theta • (turn d phi * ry d theta * turn d lam) := by
  have half : (1/2 : ℚ) • theta + (1/2 : ℚ) • theta = theta := by
    rw [← add_smul]
    norm_num
  ext i j
  simp only [global, phases, u, diagonal_mul, half]
  rfl

theorem unit_two {a b c d : R} (ha : star a = a) (hb : star b = b)
    (hc : star c = c) (hd : star d = d) (e : c*c + a*a = 1)
    (f : d*d + b*b = 1) (g : c*d + a*b = 0) :
    twoByTwo a b c d ∈ unitaryGroup Bool R := by
  have g' : d*c + b*a = 0 := by rw [mul_comm d, mul_comm b, g]
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [twoByTwo, Matrix.mul_apply, ha,hb,hc,hd,e,f,g,g']

theorem unit_x : (x : Mat R) ∈ unitaryGroup Bool R := by
  apply unit_two <;> simp
theorem unit_z : (z : Mat R) ∈ unitaryGroup Bool R := by
  apply unit_two <;> simp
theorem unit_h {r : R} (H : HadamardLaw r) : h r ∈ unitaryGroup Bool R := by
  refine unit_two H.fixed H.fixed H.fixed (by rw [star_neg,H.fixed]) ?_ ?_ ?_
  · linear_combination H.norm
  · linear_combination H.norm
  · ring

theorem unit_phases {α : Type} [DecidableEq α] [Fintype α] (d : Scalars R) (a : α → Affine) :
    phases d a ∈ unitaryGroup α R := by
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose, phases, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [spin, d.phase.norm]

theorem i_sq (d : Scalars R) (hc : d.phase.Cyclotomic) :
    spin d (piAngle 1) * spin d (piAngle 1) = -1 := by
  have e := hc ⟨2,by decide⟩
  change (Polynomial.cyclotomic 2 R).IsRoot (d.phase.u (piAngle (4 / (2:ℕ)))) at e
  rw [Polynomial.IsRoot, Polynomial.cyclotomic_two] at e
  norm_num at e
  unfold spin
  rw [← d.phase.add, show piAngle 1 + piAngle 1 = piAngle 2 by
    simp [piAngle]; norm_num]
  exact eq_neg_of_add_eq_zero_left e

theorem unit_ry (d : Scalars R) (a : Affine) (hc : d.phase.Cyclotomic)
    (hk : d.supports .half) : ry d a ∈ unitaryGroup Bool R := by
  have hn : spin d (-a) * spin d a = 1 := by
    unfold spin
    rw [← d.phase.add, neg_add_cancel, d.phase.zero]
  have hi := i_sq d hc
  have his : star (spin d (piAngle 1)) = -spin d (piAngle 1) := by
    let i := spin d (piAngle 1)
    have e : star i * i = 1 := d.phase.norm _
    calc
      star i = star i * (-(i*i)) := by rw [show i*i = -1 from hi, neg_neg, mul_one]
      _ = -i := by rw [mul_neg, ← mul_assoc, e, one_mul]
  obtain ⟨hk,hks⟩ := hk
  have hs : star (spin d a) = spin d (-a) := (d.phase.neg a).symm
  have ht : star (spin d (-a)) = spin d a := by rw [← hs, star_star]
  have c : star (cosine d a) = cosine d a := by
    rw [cosine, star_mul, star_add, hs, ht, hks]; ring
  have s : star (sine d a) = sine d a := by
    rw [sine, star_mul, star_mul, star_sub, hs,ht,his,hks]; ring
  have norm : sine d a * sine d a + cosine d a * cosine d a = 1 := by
    unfold sine cosine
    linear_combination
      (spin d (-a) - spin d a)^2 * d.half^2 * hi + 4*d.half^2 * hn + (2*d.half+1) * hk
  apply unit_two c (by rw [star_neg, s]) s c norm
  · rw [neg_mul_neg, add_comm, norm]
  · ring

variable {n : ℕ}

/-- Block diagonal action indexed by the assignment on the other wires. -/
def wire (n : ℕ) (cs : List ℕ) (t : ℕ) (v : Mat R) : Matrix (Basis n) (Basis n) R :=
  if ht : t < n then
    let target : Fin n := ⟨t,ht⟩
    let block := fun rest : ({i : Fin n // i ≠ target} → Bool) =>
      if cs.all (fun q => if hq : q < n ∧ q ≠ t then
        rest ⟨⟨q,hq.1⟩, fun e => hq.2 (congrArg Fin.val e)⟩ else false)
      then v else 1
    let split := Equiv.funSplitAt target Bool
    (blockDiagonal block).submatrix split split
  else 1

theorem unit_wire (cs : List ℕ) (t : ℕ) {v : Mat R} (hv : v ∈ unitaryGroup Bool R) :
    wire n cs t v ∈ unitaryGroup (Basis n) R := by
  unfold wire
  split
  · apply submatrix_equiv_mem_unitary.mpr
    apply mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_one]
    congr 1
    funext i
    dsimp
    split
    · exact mem_unitaryGroup_iff'.mp hv
    · simp
  · exact (unitaryGroup _ _).one_mem

def swap (n : ℕ) (cs : List ℕ) (a b : ℕ) : Matrix (Basis n) (Basis n) R :=
  let ab := wire n (a :: cs) b x
  ab * wire n (b :: cs) a x * ab

def gate (d : Scalars R) (n : ℕ) (g : Gate) (args : List Affine) (qs : List ℕ) :
    Matrix (Basis n) (Basis n) R :=
  let a := args[0]?.getD 0
  let b := args[1]?.getD 0
  let c := args[2]?.getD 0
  let w := qs.getLast?.getD 0
  let lift := wire (R := R) n qs.dropLast w
  match g with
  | .id => 1
  | .x | .cx | .ccx => lift x
  | .y | .cy => lift (turn d (piAngle (1/2)) * x * turn d (piAngle (-1/2)))
  | .z | .cz => lift z
  | .h | .ch => lift (h d.h)
  | .s => lift (turn d (piAngle (1/2)))
  | .sdg => lift (turn d (piAngle (-1/2)))
  | .t => lift (turn d (piAngle (1/4)))
  | .tdg => lift (turn d (piAngle (-1/4)))
  | .sx => lift (h d.h * turn d (piAngle (1/2)) * h d.h)
  | .rx | .crx => lift (rx d a)
  | .ry | .cry => lift (ry d a)
  | .rz | .crz => lift (rz d a)
  | .p | .cp => lift (turn d a)
  | .u => lift (u d a b c)
  | .u3 => lift (global d ((-1/2 : ℚ) • (a+b+c)) * u d a b c)
  | .cu => lift (global d (args[3]?.getD 0) * u d a b c)
  | .gphase => global d a
  | .swap | .cswap => swap n qs.dropLast.dropLast (qs.dropLast.getLast?.getD 0) w

def denote (d : Scalars R) (n : ℕ) (c : Call) :=
  gate d n c.gate (c.args.map normalize) c.wires

set_option maxHeartbeats 700000 in
theorem unitary (d : Scalars R) (n : ℕ) (c : Call)
    (ok : ∀ f ∈ c.needs, d.supports f) :
    denote d n c ∈ unitaryGroup (Basis n) R := by
  rcases c with ⟨g,a,q⟩
  have unit_mul {α : Type} [DecidableEq α] [Fintype α] {v w : Matrix α α R}
      (hv : v ∈ unitaryGroup α R) (hw : w ∈ unitaryGroup α R) :
      v*w ∈ unitaryGroup α R := (unitaryGroup α R).mul_mem hv hw
  have turns (t : Affine) : turn d t ∈ unitaryGroup Bool R := unit_phases _ _
  have rotations (t : Affine) : rz d t ∈ unitaryGroup Bool R := unit_phases _ _
  have globals (t : Affine) {α : Type} [DecidableEq α] [Fintype α] :
      global d t ∈ unitaryGroup α R := unit_phases _ _
  have Y (hc : d.supports .cyclotomic) (hk : d.supports .half) (t : Affine) :=
    unit_ry d t hc hk
  have U (hc : d.supports .cyclotomic) (hk : d.supports .half) (t b v : Affine) :
      u d t b v ∈ unitaryGroup Bool R :=
    unit_mul (unit_mul (turns b) (Y hc hk t)) (turns v)
  cases g <;> simp only [denote, gate]
  case id => exact (unitaryGroup _ _).one_mem
  case x | cx | ccx => exact unit_wire _ _ unit_x
  case y | cy => exact unit_wire _ _ (unit_mul (unit_mul (turns _) unit_x) (turns _))
  case z | cz => exact unit_wire _ _ unit_z
  case h | ch => exact unit_wire _ _ (unit_h (ok .hadamard (by simp [Call.needs])))
  case s | sdg | t | tdg | p | cp => exact unit_wire _ _ (turns _)
  case sx =>
    have hh := unit_h (r := d.h) (ok .hadamard (by simp [Call.needs]))
    exact unit_wire _ _ (unit_mul (unit_mul hh (turns _)) hh)
  case rx | crx =>
    have hh := unit_h (r := d.h) (ok .hadamard (by simp [Call.needs]))
    exact unit_wire _ _ (unit_mul (unit_mul hh (rotations _)) hh)
  case ry | cry =>
    exact unit_wire _ _ (Y (ok _ (by simp [Call.needs])) (ok _ (by simp [Call.needs])) _)
  case rz | crz => exact unit_wire _ _ (rotations _)
  case u => exact unit_wire _ _ (U (ok _ (by simp [Call.needs])) (ok _ (by simp [Call.needs])) _ _ _)
  case u3 | cu =>
    exact unit_wire _ _ (unit_mul (globals _)
      (U (ok _ (by simp [Call.needs])) (ok _ (by simp [Call.needs])) _ _ _))
  case gphase => exact globals _
  case swap | cswap =>
    exact unit_mul (unit_mul (unit_wire _ _ unit_x) (unit_wire _ _ unit_x)) (unit_wire _ _ unit_x)

end Exact
end LLVQM.IR
