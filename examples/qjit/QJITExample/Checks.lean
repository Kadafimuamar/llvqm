import QJITExample.Main
import LLVQM.QJIT.Proof

namespace QJITExample

open LLVQM LLVQM.IR LLVQM.QJIT Matrix

theorem entry_operator {R : Type} [CommRing R] [StarRing R] (d : Scalars R)
    (T : Type) (n : Nat) (args : Inputs T n) :
    circuit d (signature.frame T n args).layout.qubits.length (entry.code T n args) =
      circuit d (signature.frame T n args).layout.qubits.length (finish.code T n args) *
        (circuit d (signature.frame T n args).layout.qubits.length (entangle.code T n args) *
          circuit d (signature.frame T n args).layout.qubits.length (prepare.code T n args)) :=
  (link_operator d linked finish T n args).trans
    (congrArg (circuit d (signature.frame T n args).layout.qubits.length (finish.code T n args) * ·)
      (link_operator d prepare entangle T n args))

universe u

private def abstractSignature : Signature.{u,u,0} where
  Args := fun T _ => T
  Result := fun _ _ _ => Unit
  frame := fun _ n _ => Frame.positional n []
  decode := fun _ _ _ _ => pure ()

private def emptyFamily : Family abstractSignature.{u} := ⟨fun _ _ _ => []⟩

example (T : Sort u) (value : T) :
    (emptyFamily.link emptyFamily).code T 1 value = [] := rfl

example : (emptyFamily.{0}.link emptyFamily).code True 1 True.intro = [] := rfl
example : (emptyFamily.{2}.link emptyFamily).code Type 1 Nat = [] := rfl

private abbrev SignatureAlias := signature

example (f : Family SignatureAlias) : Family signature := entry.link f

example (_f : Family abstractSignature.{1}) : True := by
  fail_if_success have _ := entry.link _f
  trivial

private def run (test : Except String Bool) : Bool :=
  match test with
  | .ok true => true
  | _ => false

private def rejected : Except String a → Bool
  | .ok _ => false
  | .error _ => true

private def matching (key : Key) (width : Nat) (payload : Job) :=
  Request.matchPayload (scope := scope) (sig := signature) key width payload

private def check (label : String) (test : Except String Bool) : IO Unit :=
  unless run test do throw (IO.userError s!"qJIT regression failed: {label}")

#eval check "scoped payload" (do
    let color ← request "color" 4
    let alternate ← request "switch" 4
    let composite ← request "composite" 5
    let same := match matching color.key color.width color with
      | .ok value => value.down.target.val == 3
      | .error _ => false
    return same &&
      rejected (matching color.key 4 alternate) &&
      rejected (matching color.key 5 color) &&
      rejected (matching (.colorFunction 4) 5 composite))

#eval check "exact instance and ordered readout" (do
    let color ← request "color" 4
    let alternate ← request "switch" 4
    let first ← entry.prepare color
    let second ← entry.prepare alternate
    let direct ← reference color
    let result ← first.complete [false, true, false] ""
    return first.instance'.val.program == direct.program &&
      first.artifact.qir.requiredQubits == 4 && first.artifact.qir.requiredResults == 2 &&
      first.artifact.qir.recorded == [1,0,1] &&
      rejected (first.artifact.checkText second.artifact.text) &&
      rejected (first.artifact.checkText "invalid QIR") &&
      rejected (first.complete [true] "") &&
      result.response.value.bits.toArray.toList == [false, true, false])

#eval check "unsupported realization" (do
    let job ← request "color" 4
    let unsupported : Family signature := ⟨fun _ _ _ => [⟨.y, [], [0]⟩]⟩
    return rejected (unsupported.prepare job))

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``entry_operator
  unless (axioms.filter (!allowed.contains ·)).isEmpty do
    throwError "entry_operator relies on unapproved axioms {axioms}"

end QJITExample
