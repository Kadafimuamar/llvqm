import LLVQM.IR.Semantics

/-! The theorem checks the literal file, including both equations and readout order.
Lake tracks the example as an input to this proof. -/
noncomputable section
namespace LLVQM.IR.Bell
open LLVQM.Quantum Matrix
open LLVQM.Quantum.Bell (pair rest_eq)

abbrev program : LLVQM.IR.Program where
  theory := some "Bell"
  laws := [⟨0,["2","h","*","h","*"],["1"]⟩, ⟨0,["h","star"],["h"]⟩]
  qubits := ["a","b"]
  code := [⟨.h,[],[0]⟩, ⟨.cx,[],[0,1]⟩]
  outputs := [0,1]

def source := include_str "../../../examples/bell.llq"

set_option cbv.maxSteps 500000 in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
theorem bell_checked : read source = .ok program := by cbv

theorem accepted : ∃ ls, Grammar source ls ∧ Valid ls program := frontend_sound bell_checked

/- The literal .llq example compiles to the very machine program used in
    the probability proof, with the same wire and result numbering. -/
set_option cbv.maxSteps 550000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem lower : (fromIR source >>= fun m => m.lower) = .ok Quantum.Bell.program := by
  unfold fromIR Module.parse
  rw [bell_checked]
  have checked : read program.render = .ok program := by cbv
  let m : Module := ⟨program, checked⟩
  change (m.program.validate >>= fun m => m.lower) = _
  rw [m.validate]
  rfl

variable {R : Type} [CommRing R] [StarRing R]

def assignment (r : R) (H : HadamardLaw r) : Assignment program R where
  symbols := fun _ _ _ => r
  phase := trivialPhase R
  half := 0
  features := by intro f hf; cases hf
  laws := by
    intro n t u law ρ
    obtain ⟨e,he,hn,ht,hu⟩ := law
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> subst n
    · change some ((1+1 : Term 0) * .const "h" * .const "h") = some t at ht
      change some (1 : Term 0) = some u at hu
      cases ht; cases hu
      change (1+1)*r*r = 1
      simpa only [one_add_one_eq_two] using H.norm
    · change some (adj (.const "h" : Term 0)) = some t at ht
      change some (.const "h" : Term 0) = some u at hu
      cases ht; cases hu
      exact H.fixed

theorem h_law (m : Assignment program R) : HadamardLaw m.data.h :=
  m.support (f := .hadamard) (Or.inr ⟨rfl, Or.inl (by decide)⟩)

private def pairs : Bool × Bool ≃ Basis 2 where
  toFun q := pair q.1 q.2
  invFun i := (i 0, i 1)
  left_inv q := by cases q; simp [pair]
  right_inv i := by
    funext j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp [pair]

private theorem sum_two {S : Type} [AddCommMonoid S] (f : Basis 2 → S) :
    ∑ i, f i = f (pair true true) + f (pair true false) +
      (f (pair false true) + f (pair false false)) := by
  rw [← pairs.sum_comp f, Fintype.sum_prod_type]
  simp [pairs]

theorem column (d : Scalars R) (i : Basis 2) :
    amplitude d program i = if i 0 = i 1 then d.h else 0 := by
  change (((1 : Matrix (Basis 2) (Basis 2) R) * Exact.wire 2 [0] 1 (Exact.x : Exact.Mat R)) * Exact.wire 2 [] 0 (Exact.h d.h) : Matrix (Basis 2) (Basis 2) R)
    i (fun _ => false) = _
  rw [one_mul, Matrix.mul_apply, sum_two]
  have hh (a b : Basis 2) : Exact.wire 2 [] 0 (Exact.h d.h) a b =
      if a 1 = b 1 then Exact.h d.h (a 0) (b 0) else 0 := by
    simp [Exact.wire, Matrix.blockDiagonal_apply, Equiv.funSplitAt, rest_eq 0 1 (by decide)]
  have hc (a b : Basis 2) : Exact.wire 2 [0] 1 (Exact.x : Exact.Mat R) a b =
      if a 0 = b 0 then (if a 0 then Exact.x else (1 : Exact.Mat R)) (a 1) (b 1) else 0 := by
    cases h : a 0 <;> simp [h, Exact.wire, Matrix.blockDiagonal_apply, Equiv.funSplitAt,
      rest_eq 1 0 (by decide)]
  simp only [hh, hc]
  cases a : i 0 <;> cases b : i 1 <;>
    simp [pair, Exact.x, Exact.h, Exact.twoByTwo, Matrix.one_apply]

theorem bell_weights (d : Scalars R) (a b : Bool) :
    readoutWeight d program [a,b] = if a = b then weight d.h else 0 := by
  change (∑ i : Basis 2, if [i 0, i 1] = [a,b] then weight (amplitude d program i) else 0) = _
  have zero : weight (0 : R) = 0 := Subtype.ext (show star (0:R) * 0 = 0 by simp)
  rw [sum_two]
  cases a <;> cases b <;> simp [column, pair, zero]

theorem bell_probability (m : Assignment program R) (P : Probability R) (a b : Bool) :
    P.p (readoutWeight m.data program [a,b]) = if a = b then 1/2 else 0 := by
  have h := h_law m
  have norm : weight m.data.h + weight m.data.h = (1 : W R) := by
    apply Subtype.ext
    change star m.data.h * m.data.h + star m.data.h * m.data.h = 1
    rw [h.fixed, ← two_mul, ← mul_assoc, h.norm]
  have e := congrArg P.p norm
  rw [map_add, P.one] at e
  rw [bell_weights]
  split
  · exact (eq_div_iff (by norm_num : (2 : NNReal) ≠ 0)).2 (by rw [mul_two,e])
  · exact map_zero _

def complexModel : Assignment program ℂ :=
  assignment ↑(Real.sqrt (1/2)) (standard_supports (fun _ => 0) .hadamard)

theorem realizable : program.Realizable := ⟨ℂ, inferInstance, inferInstance, inferInstance,
  ⟨complexModel⟩⟩

theorem complex_column (i : Basis 2) :
    amplitude complexModel.data program i =
     (Quantum.Bell.CX.val * Quantum.Bell.H.val) i (fun _ => false) := by
  rw [column, Quantum.Bell.column]
  rfl

theorem agrees (a b : Bool) :
    (complexProbability.p (readoutWeight complexModel.data program [a,b]) : ℝ) =
    Quantum.probability Quantum.Bell.program [a,b] := by
  rw [bell_probability, Quantum.Bell.program_probability]
  split <;> norm_num

local instance : StarRing (ZMod 7) := starRingOfComm

def modSeven : Assignment program (ZMod 7) :=
  assignment 2 ⟨rfl, by decide⟩

theorem modSeven_weights (a b : Bool) :
    (readoutWeight modSeven.data program [a,b]).val = if a = b then 4 else 0 := by
  rw [bell_weights]
  split
  · change (2:ZMod 7) * 2 = 4
    decide
  · rfl

theorem modSeven_normalized :
    ∑ o ∈ outcomes program, readoutWeight modSeven.data program o = 1 :=
  readout_normalized bell_checked modSeven

/-- Additivity and normalization alone already exclude positive characteristic. -/
theorem no_probability : ¬Nonempty (Probability (ZMod 7)) := by
  rintro ⟨P⟩
  have seven : (7 : ℕ) • (1 : W (ZMod 7)) = 0 := by
    apply Subtype.ext
    change (W (ZMod 7)).subtype (7 • (1 : W (ZMod 7))) = 0
    rw [map_nsmul, map_one]
    decide
  have h := congrArg P.p seven
  rw [map_nsmul, P.one, map_zero] at h
  norm_num at h

theorem h_value (m : Assignment program R) : hValue m.symbols = m.data.h := by
  change _ = (Term.const "h" : Term 0).eval m.interp Fin.elim0
  symm
  apply congrArg (m.symbols "h" 0)
  funext i
  exact Fin.elim0 i

/-- The syntactic H map on two amplitudes evaluates to the same H column as
    the direct circuit calculation, in both concrete models and any other. -/
theorem functor_column (m : Assignment program R) (i : Fin 2) :
    (evalFunctor (hModel m.symbols (by rw [h_value]; exact h_law m))).map
        HArrow (fun j => if j = 0 then 1 else 0) i =
      amplitude m.data program (pair (i != 0) (i != 0)) := by
  rw [HArrow_eval, column]
  simp [had, h_value, pair]

end LLVQM.IR.Bell
