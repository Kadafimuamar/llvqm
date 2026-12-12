import LLVQM.Machine

/-! An executable reference machine for small circuits. Amplitude index i
uses bit q for wire q. A caller supplies the measurement samples so that
runs can be replayed exactly, including the hidden measurements in resets. -/
namespace LLVQM.StateVector

structure Amplitude where
  re : Float
  im : Float
  deriving Repr, Inhabited

def Amplitude.normSq (z : Amplitude) : Float := z.re * z.re + z.im * z.im

private def real (x : Float) : Amplitude := ⟨x, 0⟩
private def phase (x : Float) : Amplitude := ⟨x.cos, x.sin⟩
private def scale (x : Float) (z : Amplitude) : Amplitude := ⟨x*z.re, x*z.im⟩

instance : Add Amplitude where
  add a b := ⟨a.re + b.re, a.im + b.im⟩

instance : Mul Amplitude where
  mul a b := ⟨a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re⟩

private structure Matrix where
  a : Amplitude
  b : Amplitude
  c : Amplitude
  d : Amplitude

private def diagonal (a d : Amplitude) : Matrix := ⟨a, real 0, real 0, d⟩

private def uGate (theta phi lambda : Float) (factor : Amplitude) : Matrix :=
  let c := (theta / 2).cos
  let s := (theta / 2).sin
  ⟨scale c factor, scale (-s) (factor * phase lambda), scale s (factor * phase phi),
   scale c (factor * phase phi * phase lambda)⟩

private def pi : Float := 3.141592653589793

/-- Matrix on the target when all controls are set. Swaps and global
phase are handled separately. -/
private def matrix (g : Gate) (args : List Float) : Matrix :=
  let a := args.headD 0
  let c := (a / 2).cos
  let s := (a / 2).sin
  match g with
  | .x | .cx | .ccx => ⟨real 0, real 1, real 1, real 0⟩
  | .y | .cy => ⟨real 0, ⟨0, -1⟩, ⟨0, 1⟩, real 0⟩
  | .z | .cz => diagonal (real 1) (real (-1))
  | .h | .ch =>
    let k := Float.sqrt 0.5
    ⟨real k, real k, real k, real (-k)⟩
  | .s => diagonal (real 1) ⟨0, 1⟩
  | .sdg => diagonal (real 1) ⟨0, -1⟩
  | .t => diagonal (real 1) (phase (pi / 4))
  | .tdg => diagonal (real 1) (phase (-pi / 4))
  | .sx => ⟨⟨0.5, 0.5⟩, ⟨0.5, -0.5⟩, ⟨0.5, -0.5⟩, ⟨0.5, 0.5⟩⟩
  | .rx | .crx => ⟨real c, ⟨0, -s⟩, ⟨0, -s⟩, real c⟩
  | .ry | .cry => ⟨real c, real (-s), real s, real c⟩
  | .rz | .crz => diagonal ⟨c, -s⟩ ⟨c, s⟩
  | .p | .cp => diagonal (real 1) (phase a)
  | .u => uGate a args[1]! args[2]! (real 1)
  | .cu => uGate a args[1]! args[2]! (phase args[3]!)
  | .u3 =>
    let factor := phase (-a/2) * phase (-args[1]!/2) * phase (-args[2]!/2)
    uGate a args[1]! args[2]! factor
  | .id | .swap | .cswap | .gphase => diagonal (real 1) (real 1)

structure State where
  amplitudes : Array Amplitude
  draws : Nat := 0
  deriving Repr

def State.probabilityOne (s : State) (wire : Nat) : Float := Id.run do
  let mut prob := 0.0
  for z in s.amplitudes, i in [:s.amplitudes.size] do
    if i.testBit wire then prob := prob + z.normSq
  return prob

private def permute (v : Array Amplitude) (a b : Nat) (controls : List Nat) :=
  v.mapIdx fun i z =>
    if i.testBit a != i.testBit b && controls.all i.testBit then
      v[i ^^^ (1 <<< a) ^^^ (1 <<< b)]!
    else z

private def gate (v : Array Amplitude) (g : Gate) (args : List Float) (qs : List Nat) :=
  match g, qs with
  | .gphase, _ => v.map (phase args[0]! * ·)
  | .swap, [a,b] => permute v a b []
  | .cswap, [ctrl,a,b] => permute v a b [ctrl]
  | _, _ =>
    let target := qs.getLast!
    let controls := qs.dropLast
    let m := matrix g args
    let mask := 1 <<< target
    v.mapIdx fun i z =>
      if !controls.all i.testBit then z
      else if i.testBit target then m.c * v[i - mask]! + m.d * z
      else m.a * z + m.b * v[i + mask]!

private def measure (sample : Nat → Float) (s : State) (q : Nat) : State × Bool := Id.run do
  -- Sum both outcomes independently to avoid cancellation when p(1) ≈ 1.
  let mut p0 := 0.0
  let mut p1 := 0.0
  for z in s.amplitudes, i in [:s.amplitudes.size] do
    if i.testBit q then p1 := p1 + z.normSq else p0 := p0 + z.normSq
  let one : Bool := sample s.draws * (p0 + p1) < p1
  let norm := 1 / Float.sqrt (if one then p1 else p0)
  let collapsed := s.amplitudes.mapIdx fun i z =>
    if i.testBit q == one then scale norm z else real 0
  return (⟨collapsed, s.draws + 1⟩, one)

private def applyOp (sample : Nat → Float) (s : State) : Operation → State
  | .gate g args qs => { s with amplitudes := gate s.amplitudes g args qs }
  | .barrier _ => s
  | .reset q =>
    let (post, one) := measure sample s q
    if one then { post with amplitudes := gate post.amplitudes .x [] [q] } else post

/-- Supply independent uniform samples in [0,1) for Born-rule sampling. -/
structure Simulator where
  sample : Nat → Float
  maxQubits : Nat

def machine (sample : Nat → Float) (maxQubits : Nat := 20) : Simulator :=
  ⟨sample, maxQubits⟩

private def backend (sample : Nat → Float) : Machine State where
  init n := ⟨(Array.replicate (2^n) (real 0)).set! 0 (real 1), 0⟩
  apply := applyOp sample
  measure := measure sample

/-- Check capacity before even computing 2^n. The second guard prevents a
caller-supplied limit from overflowing a native array's address space. -/
def Simulator.run (sim : Simulator) (p : Program) : Except String (State × List Bool) := do
  let n := p.circuit.qubits
  if n > sim.maxQubits || n + 5 ≥ System.Platform.numBits then
    throw s!"state vector for {n} qubits exceeds capacity (configured limit {sim.maxQubits})"
  return (backend sim.sample).run p

end LLVQM.StateVector
