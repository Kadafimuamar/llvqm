import LLVQM.IR

namespace QuantumGenerics

open LLVQM.IR

/-- All components use one ordered wire interface and the implicit coefficient theory. -/
def unitaryProgram (n : Nat) (code : List Call) : Program :=
  { qubits := (List.range n).map (fun i => s!"q{i}"), code }

/-- A refinement of LLVQM IR with a shared interface and no terminal readout. -/
abbrev Fragment (n : Nat) := { p : Program // p = unitaryProgram n p.code }

abbrev Family := (n : Nat) → Fragment n

def Fragment.ofCode (n : Nat) (code : List Call) : Fragment n := ⟨unitaryProgram n code, rfl⟩

def Fragment.thenDo {n : Nat} (a b : Fragment n) : Fragment n :=
  .ofCode n (a.val.code ++ b.val.code)

def link (a b : Family) : Family := fun n => (a n).thenDo (b n)

def closedProgram (fragment : Fragment n) (readout : List (Fin n)) : Program :=
  { fragment.val with outputs := readout.map Fin.val }

theorem closedProgram_width (fragment : Fragment n) (readout : List (Fin n)) :
    (closedProgram fragment readout).qubits.length = n := by
  change fragment.val.qubits.length = n
  conv => lhs; rw [fragment.property]
  simp [unitaryProgram]

/-- Attach the existing LLQ checker certificate to the exact selected program. -/
def instantiate (f : Family) (n : Nat) (readout : List (Fin n)) :
    Except String { m : Module // m.program = closedProgram (f n) readout } :=
  let p := closedProgram (f n) readout
  match h : p.validate with
  | .error e => .error e
  | .ok m => .ok ⟨m, by
      change m.program = p
      unfold Program.validate at h
      split at h
      · contradiction
      · split at h
        · cases h; rfl
        · contradiction⟩

end QuantumGenerics
