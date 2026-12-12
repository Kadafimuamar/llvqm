import LLVQM

open LLVQM

private def getOk (result : Except String α) : IO α :=
  match result with
  | .ok x => pure x
  | .error e => throw (IO.userError e)

private def expect (condition : Bool) (msg : String) : IO Unit := do
  unless condition do throw (IO.userError msg)

private def rejects (result : Except String α) (context : String) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"unexpectedly accepted {context}")

private def roundTrip (p : Program) : IO Unit := do
  let qir ← getOk (fromQIR (toQIR p))
  let qasm ← getOk (fromOpenQASM (toOpenQASM p))
  expect (p.circuit == qir.circuit) s!"QIR mismatch\n{toQIR p}"
  expect (p.circuit == qasm.circuit) s!"OpenQASM mismatch\n{toOpenQASM p}"

private def bell : Circuit :=
  ⟨2, 2, [.op (.gate .h [] [0]), .op (.gate .cx [] [0, 1]), .measure 0 0, .measure 1 1], [0, 1]⟩

private def testPrograms : IO Unit := do
  let src ← IO.FS.readFile "examples/bell.qasm"
  let p ← getOk (fromOpenQASM src)
  expect (p.circuit == bell) "Bell circuit"
  expect ((QIR.encode p).profile == .base) "base profile"
  roundTrip p
  let feedback ← IO.FS.readFile "examples/feedback.qasm"
  let a ← getOk (fromOpenQASM feedback)
  expect ((QIR.encode a).profile == .adaptive) "adaptive profile"
  expect (a.circuit.code[2]? == some (.op (.gate .cx [] [0, 2]))) "broadcast with scalar"
  expect (a.circuit.code[6]? == some (.branch 0
    [.gate .sdg [] [2], .gate .ry [1.5707963267948966] [1]] [.gate .x [] [1]])) "condition polarity"
  roundTrip a
  let f ← getOk (openQASMToQIR feedback)
  let text ← getOk (qirToOpenQASM f)
  expect (text == toOpenQASM a) "end-to-end CLI pipeline"
  expect (text.contains "if (c[0])") "condition on a single bit"
  for code in ["OPENQASM 3;", "qubit q; x q;", "qubit q; measure q;",
      "qubit[2] q; bit b; measure q[0]; b = measure q[1];",
      "qubit[2] q; bit[2] b = measure q; if (b[1]) z q[0];",
      "qubit[2] q; output bit[2] b; measure q -> b;",
      "qreg q[3]; creg c[3]; barrier; reset q; c = measure q;",
      "qubit q; bit b; b = measure q; if (!b) x q; b = measure q;",
      "qubit q; bit b; b = measure q; if (b != 0) { z q; } if (b) reset q;",
      "/*multi\nline*/qubit q; // text\nrx(1 + 2*3 - 5/2) q; ry(-π/2) q; p(tau) q;",
      "qubit q; u2(pi, 0) q; phase(0.25) q; u1(0) q; rz(1.234e-17) q;",
      "qubit[2] a; qubit[2] b; CX a, b; cphase(1) a, b;"] do
    roundTrip (← getOk (fromOpenQASM code))
  for outputs in [[], [1], [1, 0], [1, 0, 1]] do
    let source ← getOk ({ bell with outputs } : Circuit).validate
    roundTrip source
    let (packed, indices) := OpenQASM.encodeWithReadout source
    expect (indices == outputs && (← getOk packed.lower).circuit == bell) "external readout map"
  let sparse ← getOk (fromOpenQASM
    "qubit q; bit[8] tmp; output bit result; x q; result=measure q; if(result) x q;")
  let compact ← getOk (qirToOpenQASM (toQIR sparse))
  let dense ← getOk (fromOpenQASM compact)
  expect (dense.circuit == ⟨1, 1, [.op (.gate .x [] [0]), .measure 0 0,
    .branch 0 [.gate .x [] [0]] []], [0]⟩) "pack sparse readout including branch"
  expect (compact == toOpenQASM dense) "packed round trip is stable"
  let scratch ← getOk (fromOpenQASM "qubit q; bit[6] b; measure q; b[3]=measure q;")
  let (external, mapping) := OpenQASM.encodeWithReadout scratch
  expect (mapping == [0] && (← getOk external.lower).circuit.results == 2) "private scratch"
  let blank ← getOk (fromOpenQASM "qubit q; bit[1024] unused; x q;")
  expect (!(toOpenQASM blank).contains "bit[1024]") "unwritten memory is not public"

private def testMachine : IO Unit := do
  let pair ← getOk bell.validate
  let entangled ← getOk (fromOpenQASM "qubit[2] q; h q[0]; cx q[0], q[1];")
  let (state, _) ← getOk ((StateVector.machine (fun _ => 0.5)).run entangled)
  expect (((state.probabilityOne 0) - 0.5).abs < 1e-12) "Bell marginal"
  expect (state.amplitudes[1]!.normSq == 0 && state.amplitudes[2]!.normSq == 0) "Bell amplitudes"
  let correction ← getOk (fromOpenQASM
    "qubit[2] q; bit[2] c; h q[0]; cx q[0], q[1]; c[0]=measure q[0];
     if(c[0]) x q[1]; reset q[0]; c[1]=measure q[1];")
  let translated ← getOk (fromQIR (toQIR correction))
  for sample in [0.25, 0.75] do
    let m := StateVector.machine fun i => if i == 0 then sample else 1 - sample
    let bit : Bool := sample < 0.5
    expect ((← getOk (m.run pair)).2 == [bit, bit]) "measurement collapse"
    let (s, outputs) ← getOk (m.run translated)
    expect (outputs == [bit, false] && s.draws == 3 && s.probabilityOne 0 == 0) "reset and feedback"
  let swaps ← getOk (fromOpenQASM
    "qubit[3] q; bit[3] b; x q[0]; cx q[0],q[1]; cswap q[0],q[1],q[2];
     ccx q[0],q[2],q[1]; rx(pi) q[0]; b = measure q;")
  let (_, bits) ← getOk ((StateVector.machine (fun _ => 0.5)).run swaps)
  expect (bits == [false, true, true]) "controls"
  rejects ((StateVector.machine (fun _ => 0.5) 1).run pair) "simulator limit"
  let huge ← getOk (fromOpenQASM "qubit[1000000000] q; x q[0];")
  rejects ((StateVector.machine (fun _ => 0.5)).run huge) "state vector allocation"

private def testGates : IO Unit := do
  let code := Gate.all.map fun g =>
    Instruction.op (.gate g (List.replicate g.parameters (-0.125)) (List.range g.arity))
  roundTrip (← getOk (Circuit.validate ⟨3, 0, code, []⟩))
  let p ← getOk (fromOpenQASM "qubit q; rx(1 + 2*3 - 5/2) q; ry(-(1+2)*.5) q;")
  expect (p.circuit.code == [.op (.gate .rx [5] [0]), .op (.gate .ry [-1.5] [0])]) "precedence"
  for (expr, angle) in [("(1/2)*2*pi", 0.0), ("5/2", 2.0), ("5.0/2", 2.5),
      ("5/2e0", 2.5), ("-5/2", -3.0), ("5/(-2)", -3.0), ("pi/2", 1.5707963267948966),
      ("9007199254740993-9007199254740992", 1.0)] do
    let program ← getOk (fromOpenQASM s!"qubit q; rx({expr}) q;")
    expect (program.circuit.code == [.op (.gate .rx [angle] [0])]) expr
    roundTrip program
  for bits in ([0, 1, 0x8000000000000000, 0x3FF921FB54442D18, 0x7FEFFFFFFFFFFFFF,
                0x800FFFFFFFFFFFFF, 0x0010000000000000] : List UInt64) do
    let n := Float.ofBits bits
    let parsed ← getOk (Number.llvmDouble.run (Number.render n))
    expect (parsed.toBits == bits) s!"decimal round trip {bits}"
  for text in ["0x3FF0000000000000", "f0x3FF0000000000000", "1.000000e+00"] do
    expect ((← getOk (Number.llvmDouble.run text)) == 1.0) "LLVM double"

-- A hand-written external input with a one-armed branch, nonzero attribute
-- group, reordered blocks, optional pointer annotations and legacy types.
private def externalIR := "define void @circuit() #7 {
entry:
  tail call void @__quantum__qis__mz__body(%Qubit* null, %Result* writeonly null)
  %0 = call i1 @__quantum__qis__read_result__body(%Result* readonly null)
  br i1 %0, label %yes, label %done
done:
  call void @__quantum__rt__result_record_output(%Result* null, i8* null)
  ret void
yes:
  call void @__quantum__qis__x__body(%Qubit* nonnull inttoptr (i64 1 to %Qubit*))
  br label %done
}
attributes #7 = { \"EntryPoint\" \"requiredQubits\"=\"2\" \"requiredResults\"=\"1\" }"

private def testReader : IO Unit := do
  rejects (fromQIR externalIR) "implicit downgrade to legacy QIR"
  let p ← getOk (fromQIR externalIR .legacy)
  expect (p.circuit == ⟨2, 1, [.measure 0 0, .branch 0 [.gate .x [] [1]] []], [0]⟩) "recover CFG"
  roundTrip p
  let src := toQIR (← getOk bell.validate)
  for (a, b) in [("h__body", "unknown__body"), ("ptr null, ptr inttoptr", "ptr %x, ptr inttoptr"),
      ("i1 false", "i1 true"), ("i64 1 to ptr", "i64 2 to ptr"), ("ret i64 0", "ret i64 3"),
      ("br label %body", "br label %entry"), ("br label %body", "br label %missing"),
      ("i64 2, ptr @out", "i64 3, ptr @out"), ("i32 2}", "i32 8}"),
      ("call void @__quantum__rt__initialize(ptr null)", ""),
      ("\"entry_point\"", "\"comment\"=\"entry_point\""),
      ("\"required_num_qubits\"=\"2\"", "\"required_num_qubits\"=\"1 2\""),
      ("\"required_num_results\"=\"2\"", "\"required_num_results\"=\"1\t2\""),
      ("\"irreversible\"", "\"comment\"=\"irreversible\""),
      ("ptr writeonly", "ptr readonly"), ("ptr @out0", "ptr null"),
      ("ptr @out0", "ptr @missing"), ("ptr @out0", "ptr @out1"),
      ("c\"out1\\00\"", "c\"out\\30\\00\""), ("c\"out0\\00\"", "c\"out\\00\\00\""),
      ("\"qir_profiles\"=\"base_profile\"", ""), ("\"output_labeling_schema\"", "\"other\""),
      ("!0, !1, !2, !3", "!0, !1, !2"), ("!0, !1, !2, !3", "!0, !1, !2, !7"),
      ("ret i64 0", "ret void"), ("\"entry_point\"", "\"entry_point\" \"entry_point\"")] do
    expect (src.contains a) s!"missing test fixture {a}"
    rejects (fromQIR (src.replace a b)) s!"{a} -> {b}"
  let withSpaces := (src.replace "llvqm" "a; b").replace ", i1 false" ",\ti1 false"
  expect ((← getOk (fromQIR withSpaces)).circuit == bell) "quoted semicolons and metadata whitespace"
  let high ← getOk (fromOpenQASM "qubit[9223372036854775809] q; x q[9223372036854775808];")
  let signed := (toQIR high).replace "i64 9223372036854775808" "i64 -9223372036854775808"
  expect ((← getOk (fromQIR signed)).circuit == high.circuit) "llvm-dis signed spelling"
  rejects (fromQIR ((toQIR p).replace "adaptive_profile" "base_profile")) "feedback in base profile"
  rejects (fromQIR (externalIR.replace "br i1 %0" "br i1 %1") .legacy) "mismatched SSA value"
  rejects (fromQIR (externalIR.replace "%Qubit* null" "%Result* null") .legacy) "wrong pointer type"

private def testExpansion : IO Unit := do
  let openProgram ← getOk (OpenQASM.parse "qubit[4] q; h q; reset q;")
  rejects (openProgram.lowerWithLimit 7) "cumulative expansion limit"
  discard (getOk (openProgram.lowerWithLimit 8))
  for src in ["qubit[5] q; h q;", "qubit[5] q; reset q;", "qubit[5] q; measure q;",
      "qubit[5] q; bit[5] b = measure q;", "qubit[5] q; barrier;", "qubit[5] q; barrier q;",
      "qubit[2] q; bit b=measure q[0]; if(b) h q; else x q;",
      "qubit[2] q; bit[2] c=measure q; output bit[2] out; out=c;"] do
    rejects ((← getOk (OpenQASM.parse src)).lowerWithLimit 4) src
  for src in ["qubit[1000000000] q; bit c; c=measure q;", "qubit[1000000000] q; cx q;",
      "output bit[1000000000] out;", "qubit[1000000000] q; h q;"] do
    rejects (fromOpenQASM src) src

private def testErrors : IO Unit := do
  for src in ["OPENQASM 2.0;", "OPENQASM 3.0; include \"missing.inc\";", "/*", "qubit[0] q;",
      "qubit q; bit q;", "qubit q; h q[0];", "bit b; h b;", "x q;", "qubit[1] q; x q[1];",
      "qubit q; cx q,q;", "qubit q; cx q;", "qubit q; rx q;", "qubit q; x(1) q;",
      "qubit q; x q", "qubit q; unknown q;", "qubit q; ry(1/0) q;", "qubit q; rz(1e999) q;",
      "qubit[2] a; qubit[1] b; cx a,b;", "qubit[2] q; bit c; c=measure q;",
      "qubit q; bit b; if(b) h q;", "qubit q; bit b; b=measure q; if(b) b=measure q;",
      "qubit q; for int i in [0:2] {x q;}", "qubit q; rx(1/(1/2)) q;",
      "qubit q;\npragma llvqm no_outputs x q;\nmeasure q;",
      "qubit q;\npragma llvqm\nno_outputs\nmeasure q;"] do
    rejects (fromOpenQASM src) src
  let pragmaTest ← getOk (fromOpenQASM "qubit q;\r\npragma\tllvqm no_outputs\r\nx q; measure q;")
  expect (pragmaTest.circuit == ⟨1, 1, [.op (.gate .x [] [0]), .measure 0 0], []⟩) "pragma line"
  for c in [Circuit.mk 1 0 [.measure 0 0] [], ⟨1, 1, [], [0]⟩, ⟨1, 0, [.op (.reset 1)], []⟩,
      ⟨1, 0, [.op (.gate .ry [Float.nan] [0])], []⟩] do
    rejects c.validate (reprStr c)

def main : IO Unit := do
  testPrograms
  testMachine
  testGates
  testReader
  testExpansion
  testErrors
  IO.println "All LLVQM tests passed."
