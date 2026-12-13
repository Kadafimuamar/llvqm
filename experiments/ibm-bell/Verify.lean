import LLVQM.Quantum
import Lean.Util.CollectAxioms

/-! Two measurements of the same Bell preparation. We tie the checked-in
OpenQASM files to the exact Lean circuits by equality with the renderer.
Run this file directly to recheck the current file contents. -/
noncomputable section
namespace LLVQM.Quantum.Bell
open Matrix Gates

def otherH : Unitary (Basis 2) := onWire 2 [] 1 Gates.hadamard

private theorem otherH_entry (i j : Basis 2) :
    otherH.val i j = if i 0 = j 0 then Gates.hadamard.val (i 1) (j 1) else 0 := by
  simp [otherH, onWire, multiplex, blockDiagonal_apply, Equiv.funSplitAt,
    rest_eq 1 0 (by decide)]

private theorem intermediate (i : Basis 2) :
    (H.val * (CX.val * H.val)) i (fun _ => false) =
      if i 0 && i 1 then -(1/2 : ℂ) else 1/2 := by
  have hs : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mul_apply, sum_two]
  cases a : i 0 <;> cases b : i 1 <;>
    simpa [H_entry, column, pair, a, b, Gates.hadamard, realGate] using hs

theorem rotated_column (i : Basis 2) :
    (otherH.val * (H.val * (CX.val * H.val))) i (fun _ => false) =
      (CX.val * H.val) i (fun _ => false) := by
  rw [Matrix.mul_apply, sum_two, column]
  cases a : i 0 <;> cases b : i 1 <;>
    simp [otherH_entry, intermediate, pair, a, b, Gates.hadamard, realGate] <;> ring

def rotated : Positive (Basis 2) :=
  (Channel.ofUnitary otherH).evolve ((Channel.ofUnitary H).evolve prepared)

private theorem evolve_mul (V : Unitary (Basis 2)) {U A : Op (Basis 2)} {ρ : Positive (Basis 2)}
    (h : ρ.matrix = U * A * Uᴴ) :
    ((Channel.ofUnitary V).evolve ρ).matrix = (V.val * U) * A * (V.val * U)ᴴ := by
  rw [unitary_evolve, h, conjTranspose_mul]
  simp only [mul_assoc]

/-- Changing both measurement bases from Z to X fixes the entire density matrix. -/
theorem rotated_eq : rotated = prepared := by
  have heq {ρ σ : Positive (Basis 2)} (h : ρ.matrix = σ.matrix) : ρ = σ := by
    cases ρ; cases σ; congr
  apply heq
  have h := evolve_mul CX (unitary_evolve H (Pure.basis (fun _ => false)).density.toPositive)
  change prepared.matrix = _ at h
  apply Matrix.ext
  intro i j
  unfold rotated
  rw [evolve_mul otherH (evolve_mul H h), h, basis_evolve, basis_evolve,
      rotated_column, rotated_column]

def xProgram : Program :=
  ⟨⟨2, 2, [.op (.gate .h [] [0]), .op (.gate .cx [] [0, 1]),
    .op (.gate .h [] [0]), .op (.gate .h [] [1]), .measure 0 0, .measure 1 1], [0, 1]⟩,
    by rfl⟩

theorem x_probability (a b : Bool) :
    probability xProgram [a,b] = if a = b then 1/2 else 0 := by
  let initial : Path 2 := ⟨rotated, fun _ => false⟩
  let path := fun i j => (initial.observe 0 0 i).observe 1 1 j
  change readout [0, 1]
    [path false false, path false true, path true false, path true true] [a, b] = _
  cases a <;> cases b <;> simp [readout, path, initial, Path.observe, rotated_eq, joint]

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 550000

private def bellIR (extra : List IR.Call) : IR.Program :=
  { qubits := ["q0", "q1"], code := [⟨.h, [], [0]⟩, ⟨.cx, [], [0, 1]⟩] ++ extra,
    outputs := [0, 1] }

/-- The certified circuit imports into LLQ, emits the literal OpenQASM
    source, and has the claimed distribution on two output bits. -/
def Certified (source : String) : Prop :=
  ∃ (m : IR.Module) (p : Program), (OpenQASM.Program.render <$> m.toBinaryOpenQASM) = .ok source ∧
    m.lower = .ok p ∧
    p.circuit.outputs.length = 2 ∧
    ∀ a b : Bool, probability p [a,b] = if a = b then 1/2 else 0

theorem zz_verified : Certified (include_str "zz.qasm") :=
  ⟨⟨bellIR [], by
      have rendered : (bellIR []).render =
          "llq 1\nqubit q0\nqubit q1\ngate h q0\ngate cx q0 q1\nmeasure q0\nmeasure q1\n" := rfl
      rw [rendered]
      cbv⟩, program, by cbv, by rfl, by rfl, program_probability⟩

theorem xx_verified : Certified (include_str "xx.qasm") :=
  ⟨⟨bellIR [⟨.h, [], [0]⟩, ⟨.h, [], [1]⟩], by
      have rendered : (bellIR [⟨.h, [], [0]⟩, ⟨.h, [], [1]⟩]).render =
          "llq 1\nqubit q0\nqubit q1\ngate h q0\ngate cx q0 q1\ngate h q0\ngate h q1\nmeasure q0\nmeasure q1\n" := rfl
      rw [rendered]
      cbv⟩, xProgram, by cbv, by rfl, by rfl, x_probability⟩

-- Inspect transitive dependencies too, including imported declarations.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``zz_verified, ``xx_verified] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"
    Lean.logInfo m!"{thm} verified with {axioms}"

end LLVQM.Quantum.Bell
