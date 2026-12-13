import LLVQM.IR.Checker

/-! LLVQM IR is the exact, executable core. The on-disk encoding is .llq.
    This module has no numerical backend or Mathlib dependency. -/
namespace LLVQM.IR

def Feature.name : Feature → String
  | .hadamard => "hadamard"
  | .phase => "phase"
  | .cyclotomic => "cyclotomic"
  | .half => "half"

def Piece.render (t : Piece) : String :=
  let n := t.factor.num
  let num := if t.symbol.isEmpty then toString n
    else if n == 1 then t.symbol
    else if n == -1 then "-" ++ t.symbol
    else s!"{n}*{t.symbol}"
  if t.factor.den == 1 then num else s!"{num}/{t.factor.den}"

def Angle.render (a : Angle) : String := String.intercalate "+" (a.map Piece.render)

def Call.tokens (wire : Nat → String) (c : Call) : List String :=
  ["gate", c.gate.name] ++ c.args.map Angle.render ++ c.wires.map wire

/-- A deterministic spelling of the whole presentation. The checker prepends
    declarations to its symbol tables and appends wires, calls and readouts. -/
def Program.render (p : Program) : String := Id.run do
  let wireNames := p.qubits.toArray
  let wire := fun i => wireNames[i]?.getD "?"
  let mut rows := #[["llq", if p.readout.isSome then "2" else "1"]]
  if let some name := p.theory then rows := rows.push ["theory", name]
  for f in p.imports.reverse do rows := rows.push ["use", f.name]
  for (s,n) in p.ops.reverse do rows := rows.push ["op", s, toString n]
  for e in p.laws.reverse do
    rows := rows.push (["axiom", toString e.vars] ++ e.lhs ++ ["="] ++ e.rhs)
  if p.hTerm != ["h"] then rows := rows.push (["bind", "h"] ++ p.hTerm)
  for name in p.params.reverse do rows := rows.push ["angle", name]
  for name in p.qubits do rows := rows.push ["qubit", name]
  for c in p.code do
    rows := rows.push (c.tokens wire)
  for i in p.outputs do rows := rows.push ["measure", wire i]
  if p.readout.isSome then
    rows := rows.push ["readout"]
    for r in p.outputRegisters do
      rows := rows.push (["output", r.name, r.shape] ++ r.slots.map toString)
  return String.intercalate "\n" (rows.toList.map (String.intercalate " ")) ++ "\n"

/-- A module carries a certificate for the actual text it emits. This also
    protects clients building IR programmatically, including imported code. -/
structure Module where
  program : Program
  checked : read program.render = .ok program
  deriving Repr

def Program.validate (p : Program) : Except String Module :=
  match h : read p.render with
  | .error msg => .error msg
  | .ok q =>
    if e : q = p then .ok ⟨p, h.trans (congrArg Except.ok e)⟩
    else .error "LLVQM IR cannot encode this program without changing it"

def Module.parse (s : String) : Except String Module := read s >>= Program.validate

def Module.render (m : Module) : String := m.program.render

theorem Module.valid (m : Module) : ∃ ls, Grammar m.render ls ∧ Valid ls m.program :=
  frontend_sound m.checked

@[simp] theorem Module.read_render (m : Module) : read m.render = .ok m.program := m.checked

@[simp] theorem Module.validate (m : Module) : m.program.validate = .ok m := by
  unfold Program.validate
  split
  · rename_i h
    rw [m.checked] at h
    contradiction
  · rename_i q h
    rw [m.checked] at h
    cases h
    simp

@[simp] theorem Module.parse_render (m : Module) : Module.parse m.render = .ok m := by
  unfold Module.parse
  rw [m.read_render]
  exact m.validate

theorem Module.parse_sound {s : String} {m : Module} (h : Module.parse s = .ok m) :
    ∃ ls, Grammar s ls ∧ Valid ls m.program := by
  unfold Module.parse at h
  cases hr : read s with
  | error => simp [hr, bind, Except.bind] at h
  | ok p =>
    change (read s >>= _) = _ at h
    rw [hr] at h
    change p.validate = .ok m at h
    unfold Program.validate at h
    split at h
    · contradiction
    · split at h
      · cases h; exact frontend_sound hr
      · contradiction

end LLVQM.IR

namespace LLVQM

def fromIR := IR.Module.parse
def toIR := IR.Module.render

end LLVQM
