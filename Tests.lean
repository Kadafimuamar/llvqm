import LLVQM
import LLVQM.LLQ.Checker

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
  let hDecl := "declare void @__quantum__qis__h__body(ptr)"
  for replacement in ["", hDecl ++ " #1", hDecl ++ " \"irreversible\"", hDecl ++ " #8",
      hDecl.replace "ptr" "double", hDecl ++ "\n" ++ hDecl] do
    rejects (fromQIR (src.replace hDecl replacement)) replacement
  discard (getOk (fromQIR (src ++ "\ndeclare void @__quantum__qis__mz__body_extra(ptr)\n")))
  let guarded ← getOk (fromOpenQASM "qubit q; bit b=measure q; if (b) h q; else x q;")
  let branchIR := toQIR guarded
  let readQIS := branchIR.replace "@__quantum__rt__read_result" "@__quantum__qis__read_result__body"
  let readDecl := "declare i1 @__quantum__qis__read_result__body(ptr readonly)"
  expect (readQIS.contains readDecl) "missing QIS read fixture"
  expect ((← getOk (fromQIR readQIS)).circuit == guarded.circuit) "QIS read declaration"
  for replacement in ["", readDecl.replace "i1" "void", readDecl ++ " #1"] do
    rejects (fromQIR (readQIS.replace readDecl replacement)) "invalid QIS read declaration"
  for sym in ["h", "x"] do
    let decl := s!"declare void @__quantum__qis__{sym}__body(ptr)"
    rejects (fromQIR (branchIR.replace decl (decl ++ " #1"))) "irreversible operation in arm"
  let withFlag := fun (behavior : Nat) (data : String) =>
    (src.replace "!0, !1, !2, !3" "!0, !1, !2, !3, !4") ++
      "\n!4 = !{i32 " ++ toString behavior ++ ", !\"extra\", " ++ data ++ "}\n"
  for merge in [1, 3, 4, 8, 9] do
    rejects (fromQIR (withFlag merge "i32 1")) "unsupported module flag behavior"
  for merge in [2, 7] do discard (getOk (fromQIR (withFlag merge "i32 1")))
  for merge in [5, 6] do discard (getOk (fromQIR (withFlag merge "!{i32 1}")))
  rejects (fromQIR (withFlag 5 "!42")) "missing flag node"
  discard (getOk (fromQIR (withFlag 6 "!5" ++ "!5 = !{i32 1}\n")))
  let withSpaces := (src.replace "llvqm" "a; b").replace ", i1 false" ",\ti1 false"
  expect ((← getOk (fromQIR withSpaces)).circuit == bell) "quoted semicolons and metadata whitespace"
  let high ← getOk (fromOpenQASM "qubit[9223372036854775809] q; x q[9223372036854775808];")
  let signed := (toQIR high).replace "i64 9223372036854775808" "i64 -9223372036854775808"
  expect ((← getOk (fromQIR signed)).circuit == high.circuit) "llvm-dis signed spelling"
  rejects (fromQIR ((toQIR p).replace "adaptive_profile" "base_profile")) "feedback in base profile"
  rejects (fromQIR (externalIR.replace "br i1 %0" "br i1 %1") .legacy) "mismatched SSA value"
  rejects (fromQIR (externalIR.replace "%Qubit* null" "%Result* null") .legacy) "wrong pointer type"

private def testExpansion : IO Unit := do
  -- 4 instruction units + 3 outputs + 2 copies. The unique output stores
  -- the first measurement and must also feed the branch before the copies.
  let mixed ← getOk (Circuit.validate ⟨2, 2, [.measure 0 0, .branch 0 [] [.gate .x [] [1]],
    .measure 1 1], [1,0,1]⟩)
  let emitted ← getOk ((QIR.encode mixed).toOpenQASMWithLimit 9)
  let recovered ← getOk ((← getOk (OpenQASM.parse emitted.render)).lowerWithLimit 9)
  let sim := StateVector.machine (fun _ => 0.5)
  expect ((← getOk (sim.run recovered)).2 == [true,false,true]) "direct and repeated results"
  rejects ((QIR.encode mixed).toOpenQASMWithLimit 8) "unrepresentable readout budget"
  let wide ← getOk (openQASMToQIR
    "qubit[33334] q; output bit[33334] b; b=measure q; measure q[0];")
  let projected ← getOk (fromOpenQASM (← getOk (qirToOpenQASM wide)))
  let (_, publicBits) := OpenQASM.encodeWithReadout projected
  expect (publicBits == List.range' 1 33334 && projected.circuit.code.length == 33335)
    "preserve public measurements within the expansion limit"
  let sparse ← getOk (openQASMToQIR
    "qubit q; bit[18446744073709551614] tmp; output bit x; x=measure q; tmp[0]=measure q;")
  let compact ← getOk (fromOpenQASM (← getOk (qirToOpenQASM sparse)))
  expect (compact.circuit.results == 2 && compact.circuit.outputs == [1]) "sparse explicit readout"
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

-- These qualified names were used before the namespace migration.
example {ops n ts t} (h : LLQ.readTerm ops n ts = some t) :
    LLQ.ParsesTerm ops n ts t := LLQ.readTerm_sound h

example (p : LLQ.Program) (h : p.theory = none) :
    ∀ c ∈ p.code, ∀ f ∈ c.needs, p.provides f := LLQ.infer_sound p h

private def testLegacyIR : IO Unit := do
  let p ← getOk (LLQ.read "llq 1\nqubit a\ngate h a")
  expect (p.code.map LLQ.Call.gate == [.h] && LLQ.address p "a" == some 0) "legacy IR projections"
  expect (decide (LLQ.Program.needs p = [LLQ.Feature.hadamard])) "legacy IR requirements"
  expect (decide (LLQ.readTerm [] 1 ["?0"] = some (LLQ.Term.var 0))) "legacy IR terms"

private def testIR : IO Unit := do
  let exampleFile := fun name => IO.FS.readFile s!"examples/{name}.llq"
  let source ← exampleFile "bell"
  let explicit ← getOk (IR.read source)
  let inferred ← getOk (IR.read (← exampleFile "inferred"))
  expect (decide (explicit.code = inferred.code ∧ explicit.outputs = [0,1] ∧
    inferred.outputs = [0,1] ∧ explicit.needs = [.hadamard] ∧
    inferred.assumptions = [.hadamard] ∧ explicit.assumptions = [] ∧ explicit.explicitH))
    "LLVQM IR Bell theory and ordered readout"
  let swapped ← getOk (IR.read (source.replace "cx a b" "cx b a"))
  expect (decide (swapped.code ≠ explicit.code)) "CX direction was lost"
  let reverseOut ← getOk (IR.read (source.replace "measure a\nmeasure b" "measure b\nmeasure a"))
  expect (reverseOut.outputs == [1,0]) "readout order"
  let custom ← getOk (IR.read (← exampleFile "coefficients"))
  expect (decide (custom.explicitH ∧ custom.hTerm = ["root","f"])) "bound coefficient"
  let inverse ← getOk (IR.read ("llq 1\ntheory Inverse\nop s 0\naxiom 0 s star = s\n" ++
    "axiom 0 s s * = 2\naxiom 0 s h * = 1\nqubit a\ngate h a"))
  expect (decide inverse.inverseH) "derive h from s"
  let rotations ← getOk (IR.read (← exampleFile "rotations"))
  expect (decide (rotations.needs = [.phase, .cyclotomic] ∧
    rotations.qubits = ["q"] ∧ rotations.params = ["theta"] ∧ rotations.outputs = [0] ∧
    rotations.code = [⟨.rz, [[⟨1/3,"theta"⟩]], [0]⟩, ⟨.rz, [[⟨2/3,"theta"⟩]], [0]⟩,
      ⟨.rz, [[⟨1/4,"pi"⟩]], [0]⟩])) "rational rotation circuit"
  let ok := fun body => getOk (IR.read ("llq 1\n" ++ body))
  let opArgs := IR.readTerm [("f",2)] 2 ["?0","?1","f"]
  let expected : IR.Term 2 := .app (.named "f" 2) fun i => .var i
  expect (decide (opArgs = some expected)) "postfix argument order"
  let signed ← ok "theory T\nuse phase\nuse cyclotomic\nangle θ\nqubit a\ngate rz -θ/3+π/4+1 a"
  expect (decide (signed.code = [⟨.rz, [[⟨-1/3,"θ"⟩,⟨1/4,"pi"⟩,⟨1,""⟩]], [0]⟩]))
    "signed affine angle"
  discard (ok "theory T\nuse hadamard\nqubit a\ngate h a")
  discard (ok "theory T\nuse phase\nuse cyclotomic\nuse half\nqubit a\ngate ry pi a")
  discard (ok "op f 0\naxiom 0 f neg f + = 0")
  discard (ok "gate gphase 1/7")
  discard (ok "op f 2\naxiom 2 ?0 ?1 f = ?0\nqubit a\ngate x a")
  discard (ok "theory NoWitness\naxiom 0 0 = 1")
  discard (ok "# comment\r\nqubit\ta\r\ngate x a#end")
  for g in Gate.all do
    let args := List.replicate g.parameters "pi/4" ++ ["a","b","c"].take g.arity
    let text := "qubit a\nqubit b\nqubit c\ngate " ++ String.intercalate " " (g.name :: args)
    let p ← ok text
    expect (p.code.map IR.Call.gate == [g]) s!"LLVQM IR {g.name}"
    rejects (IR.read ("llq 1\n" ++ text ++ " c")) s!"LLVQM IR extra argument to {g.name}"
  for src in ["", "llq 2", "llq 1 extra", source ++ "\n?", source ++ "\nqubit x",
      source.replace "h star = h" "h star = 1", source.replace "2 h * h *" "2 h *",
      source.replace "qubit a" "op r 0\nbind h r\nqubit a"] do
    rejects (IR.read src) src
  for body in ["use hadamard", "theory T\nuse missing", "qubit a\ntheory T", "angle pi",
      "op f 0\nangle f", "op f 0\nop f 1", "angle a\nqubit a", "qubit a\nqubit a",
      "axiom 0 x = x", "axiom 1 ?1 = ?0", "axiom 0 1 = 2 1", "axiom 0 1 2",
      "axiom 0 1 = 1 = 1", "op f 2\naxiom 0 1 f = 0", "bind h ?0", "bind h 1\nbind h 2", "bind h h",
      "op f 1\nbind h f", "gate z b", "qubit a\ngate cx a a", "qubit a\ngate cx a",
      "qubit a\ngate unknown a", "measure a", "qubit a\nmeasure a\nmeasure a",
      "qubit a\nmeasure a\ngate x a", "qubit a\noutput a", "theory T\nqubit a\ngate h a",
      "theory T\nuse phase\nuse cyclotomic\nqubit a\ngate ry pi a",
      "theory T\nuse phase\nqubit a\ngate rz pi/4 a", "qubit a\ngate rz a"] do
    rejects (IR.read ("llq 1\n" ++ body)) body
  for angle in ["theta/0", "theta*phi", "theta*2", "theta/", "theta+", "?", "pi/-2",
      "1.2", "1//2", "1e3", "t", "-","2*", "1/2/3"] do
    rejects (IR.read s!"llq 1\nangle theta\nangle phi\nqubit a\ngate rz {angle} a") angle

private def testIRPeriods : IO Unit := do
  let π := 3.141592653589793
  let rx ← getOk (fromIR "llq 1\nangle t\nqubit a\ngate rx t a\nmeasure a")
  let backend := StateVector.machine (fun _ => 0.5)
  for (k, bit) in [("18014398509481984", false), ("18014398509481985", true),
      ("-18014398509481985", true), ("-18014398509481984", false)] do
    let p ← getOk (rx.lower [("t", k ++ "*pi")])
    expect ((← getOk (backend.run p)).2 == [bit]) "large symbolic RX"
    roundTrip p
  let mixed ← getOk (rx.lower [("t", "18014398509481984*pi+pi/4+-1/2")])
  expect (mixed.circuit.code.head? == some (.op (.gate .rx [π/4 - 0.5] [0]))) "radian offset"
  let huge := String.ofList ('4' :: List.replicate 410 '0')
  let tiny ← getOk (rx.lower [("t", "-" ++ huge ++ "*pi+-pi/7")])
  expect (tiny.circuit.code.head? == some (.op (.gate .rx [-π/7] [0]))) "large negative period"
  -- A 2π shift changes the sign of half-angle rotations, even in a controlled block.
  for (g, expected) in ([(.rx,[2*π]), (.ry,[2*π]), (.rz,[2*π]),
      (.crx,[2*π]), (.cry,[2*π]), (.crz,[2*π]), (.gphase,[0]), (.p,[0]), (.cp,[0]),
      (.u,[2*π,0,0]), (.cu,[2*π,0,0,0]), (.u3,[0,2*π,2*π])] : List (Gate × List Float)) do
    let args := List.replicate g.parameters "18014398509481986*pi"
    let words := ["gate", g.name] ++ args ++ ["a","b"].take g.arity
    let m ← getOk (fromIR ("llq 1\nqubit a\nqubit b\n" ++ String.intercalate " " words))
    let p ← getOk m.lower
    expect (p.circuit.code == [.op (.gate g expected (List.range g.arity))]) s!"period of {g.name}"
    expect ((toIR m).contains "18014398509481986*pi") "preserve exact source coefficient"

private def testPortableU3 : IO Unit := do
  -- Qiskit gives u3 and U the same meaning, so the portable output must
  -- make the phase explicit. Check both columns with complex amplitudes.
  let backend := StateVector.machine (fun _ => 0.5)
  for prep in ["", "x q;"] do
    let p ← getOk (fromOpenQASM s!"qubit q; {prep} u3(pi/3,-pi/5,pi/7) q;")
    let (out, _) := OpenQASM.encodeWithReadout p
    expect (!out.render.contains "u3(" && out.render.contains "gphase(") "portable u3 spelling"
    let original ← getOk (backend.run p)
    let exported ← getOk (backend.run (← getOk (fromOpenQASM out.render)))
    for a in original.1.amplitudes, b in exported.1.amplitudes do
      expect ((a.re - b.re).abs < 1e-12 && (a.im - b.im).abs < 1e-12) "u3 matrix entry"

private def testIRAdapters : IO Unit := do
  let source ← IO.FS.readFile "examples/bell.llq"
  for name in ["inferred", "coefficients", "bell", "rotations"] do
    let src ← IO.FS.readFile s!"examples/{name}.llq"
    let m ← getOk (fromIR src)
    let printed := toIR m
    expect (decide ((← getOk (fromIR printed)).program = m.program)) s!"IR round trip {name}"
    expect (toIR (← getOk (fromIR printed)) == printed) s!"IR stable spelling {name}"
  let m ← getOk (fromIR source)
  expect ((← getOk m.lower).circuit == bell) "IR Bell lowering"
  expect ((← getOk (fromQIR (← getOk (irToQIR source)))).circuit == bell) "IR to QIR"
  expect ((← getOk (fromOpenQASM (← getOk (irToOpenQASM source)))).circuit == bell) "IR to QASM"
  let impQIR ← getOk (qirToIR (← IO.FS.readFile "examples/bell.ll"))
  let impQASM ← getOk (openQASMToIR (← IO.FS.readFile "examples/bell.qasm"))
  expect (impQIR == impQASM && (← getOk (← getOk (fromIR impQIR)).lower).circuit == bell)
    "same imported Bell IR"
  let backwards ← getOk (fromIR "llq 1\nqubit a\nqubit b\ngate x b\nmeasure b\nmeasure a")
  let backend := StateVector.machine (fun _ => 0.25)
  expect ((← getOk (backend.run (← getOk backwards.lower))).2 == [true, false]) "IR result order"
  let custom ← getOk (fromIR (← IO.FS.readFile "examples/coefficients.llq"))
  rejects custom.lower "custom H binding"
  rejects (irToQIR "llq 1\naxiom 0 0 = 1") "inconsistent coefficient theory"
  rejects (IR.Program.validate {qubits := ["q"], outputs := [2]}) "invalid generated IR"
  let rot ← getOk (fromIR (← IO.FS.readFile "examples/rotations.llq"))
  expect ((toIR rot).contains "gate rz 2*theta/3 q") "symbolic angle spelling"
  let compiled ← getOk (rot.lower [("theta", "pi/2")])
  let π := 3.141592653589793
  expect (compiled.circuit.code == [.op (.gate .rz [π/6] [0]), .op (.gate .rz [π/3] [0]),
    .op (.gate .rz [π/4] [0]), .measure 0 0]) "IR substitution"
  for bindings in [[], [("theta","theta")], [("theta","pi/0")], [("x","1")],
      [("theta","1"), ("theta","2")]] do
    rejects (rot.lower bindings) "invalid angle environment"
  let exact ← getOk (fromIR
    "llq 1\ntheory T\nuse phase\nuse cyclotomic\nangle θ\nqubit a\ngate rz -θ/3+π/4+-3/2 a")
  expect ((toIR exact).contains "-θ/3+pi/4+-3/2") "signed IR expression"
  let cancel ← getOk (exact.lower [("θ", "3*pi/4")])
  expect (cancel.circuit.code == [.op (.gate .rz [-1.5] [0])]) "collect exact terms before rounding"
  for f in [0.0, 0.1, -0.75, π, Float.ofBits 1, Float.ofBits 0x0010000000000000,
      Float.ofBits 0x7FEFFFFFFFFFFFFF] do
    let p ← getOk (Circuit.validate ⟨1, 0, [.op (.gate .rx [f] [0])], []⟩)
    let ir ← getOk p.toIR
    expect ((← getOk ir.lower).circuit == p.circuit) s!"dyadic round trip {f.toBits}"
  for g in Gate.all do
    let args := List.replicate g.parameters "pi/4" ++ ["a","b","c"].take g.arity
    let text := "llq 1\nqubit a\nqubit b\nqubit c\ngate " ++ String.intercalate " " (g.name :: args)
    let p ← getOk (fromIR text)
    let q ← getOk p.lower
    roundTrip q
    expect ((← getOk (← getOk q.toIR).lower).circuit == q.circuit) s!"round trip IR {g.name}"
  for src in ["qubit q; reset q;", "qubit q; barrier q;", "qubit q; bit b=measure q; x q;",
      "qubit q; bit b=measure q; if (b) x q;", "qubit q; measure q;",
      "qubit q; bit[2] b; b[0]=measure q; b[1]=measure q;",
      "qubit[9223372036854775809] q; x q[9223372036854775808];"] do
    rejects (openQASMToIR src) s!"unrepresentable IR {src}"
  for outputs in [[0], [1,0], [0,0]] do
    let p ← getOk ({bell with outputs} : Circuit).validate
    rejects p.toIR "incompatible public result order"

def main : IO Unit := do
  testPrograms
  testMachine
  testGates
  testReader
  testExpansion
  testErrors
  testLegacyIR
  testIR
  testIRPeriods
  testPortableU3
  testIRAdapters
  IO.println "All LLVQM tests passed."
