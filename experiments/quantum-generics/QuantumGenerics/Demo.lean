import QuantumGenerics.Entry
import LLVQM

open LLVQM QuantumGenerics

/-- A concrete reference assembled directly at N without the family linker. -/
private def reference (n : Nat) : Except String IR.Module := do
  let wires := (List.range n).map fun i => s!"qubit q{i}"
  let fanout := (List.range' 1 (n - 1)).map fun i => s!"gate cx q0 q{i}"
  let measurements := (List.range n).reverse.map fun i => s!"measure q{i}"
  let lines := ["llq 1"] ++ wires ++ ["gate h q0"] ++ fanout ++
    [s!"gate x q{n - 1}"] ++ measurements
  fromIR (String.intercalate "\n" lines)

private def generate (n : Nat) : Except String String := do
  let m := (← instantiate entry n (readout n)).val
  let direct ← reference n
  unless m.program == direct.program do throw "link disagrees with the concrete LLQ reference"
  let p ← direct.lower
  let qir ← m.toQIR
  let rendered := qir.render
  let parsed ← QIR.parse rendered
  unless parsed == qir && (← parsed.lower).circuit == p.circuit do
    throw "rendered QIR disagrees with the checked reference"
  let (_, first) ← (StateVector.machine (fun _ => 0.25) 8).run p
  let (_, second) ← (StateVector.machine (fun _ => 0.75) 8).run p
  unless first == true :: List.replicate (n - 1) false &&
      second == false :: List.replicate (n - 1) true do
    throw "state-vector reference disagrees with the expected two outcomes"
  return rendered

def main (args : List String) : IO UInt32 := do
  let [arg] := args | IO.eprintln "expected one qubit count N (2 through 8)"; return 2
  let some n := arg.toNat? | IO.eprintln "expected a natural-number qubit count"; return 2
  unless 2 ≤ n && n ≤ 8 do
    IO.eprintln "qubit count must be between 2 and 8"
    return 2
  match generate n with
  | .ok qir => (← IO.getStdout).putStr qir; return 0
  | .error e => IO.eprintln e; return 1
