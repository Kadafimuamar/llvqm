import LLVQM
import LLVQM.IR.RuleRewrite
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

private def parseQASM (source : String) : Except String Program :=
  OpenQASM.parse source >>= OpenQASM.Program.lower

private def parseQIR (source : String) (mode : QIR.ReadMode := .strict) : Except String Program :=
  QIR.parse source mode >>= QIR.Module.lower

private def renderQIR (p : Program) : String := (QIR.encode p).render

private def roundTripQIR (p : Program) : IO Unit := do
  let qir ← getOk (parseQIR (renderQIR p))
  expect (p.circuit == qir.circuit) s!"QIR codec mismatch\n{renderQIR p}"

private def roundTrip (p : Program) : IO Unit := do
  let m ← getOk p.toIR
  let qir ← getOk (QIR.readIR (← getOk m.toQIR).render)
  let qasm ← getOk (OpenQASM.readIR (← getOk m.toOpenQASM).render)
  expect (toIR m == toIR qir) "LLQ round trip through QIR"
  if m.program.code.any (fun c => c.gate == .u || c.gate == .u3) then
    -- OpenQASM export decomposes these gates. Its emitted form is stable.
    let reimport ← getOk (OpenQASM.readIR (← getOk qasm.toOpenQASM).render)
    expect (toIR qasm == toIR reimport) "LLQ round trip through normalized OpenQASM"
  else
    expect (decide (m.program = { qasm.program with readout := none })) "LLQ round trip through OpenQASM"

private def bell : Circuit :=
  ⟨2, 2, [.op (.gate .h [] [0]), .op (.gate .cx [] [0, 1]), .measure 0 0, .measure 1 1], [0, 1]⟩

private def testPrograms : IO Unit := do
  let src ← IO.FS.readFile "examples/bell.qasm"
  let p ← getOk (parseQASM src)
  expect (p.circuit == bell) "Bell circuit"
  expect ((QIR.encode p).profile == .base) "base profile"
  roundTrip p
  let feedback ← IO.FS.readFile "examples/feedback.qasm"
  let a ← getOk (parseQASM feedback)
  expect ((QIR.encode a).profile == .adaptive) "adaptive profile"
  expect (a.circuit.code[2]? == some (.op (.gate .cx [] [0, 2]))) "broadcast with scalar"
  expect (a.circuit.code[6]? == some (.branch 0
    [.gate .sdg [] [2], .gate .ry [1.5707963267948966] [1]] [.gate .x [] [1]])) "condition polarity"
  roundTripQIR a
  rejects (OpenQASM.readIR feedback) "OpenQASM feedback in LLQ"
  rejects (QIR.readIR (renderQIR a)) "QIR feedback in LLQ"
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
    let qasm ← getOk (OpenQASM.parse code)
    let parsed ← getOk (OpenQASM.parse qasm.render)
    expect ((← getOk parsed.lower).circuit == (← getOk qasm.lower).circuit) "OpenQASM text codec"

private def testMachine : IO Unit := do
  let pair ← getOk bell.validate
  let entangled ← getOk (parseQASM "qubit[2] q; h q[0]; cx q[0], q[1];")
  let (state, _) ← getOk ((StateVector.machine (fun _ => 0.5)).run entangled)
  expect (((state.probabilityOne 0) - 0.5).abs < 1e-12) "Bell marginal"
  expect (state.amplitudes[1]!.normSq == 0 && state.amplitudes[2]!.normSq == 0) "Bell amplitudes"
  let correction ← getOk (parseQASM
    "qubit[2] q; bit[2] c; h q[0]; cx q[0], q[1]; c[0]=measure q[0];
     if(c[0]) x q[1]; reset q[0]; c[1]=measure q[1];")
  let translated ← getOk (parseQIR (renderQIR correction))
  for sample in [0.25, 0.75] do
    let m := StateVector.machine fun i => if i == 0 then sample else 1 - sample
    let bit : Bool := sample < 0.5
    expect ((← getOk (m.run pair)).2 == [bit, bit]) "measurement collapse"
    let (s, outputs) ← getOk (m.run translated)
    expect (outputs == [bit, false] && s.draws == 3 && s.probabilityOne 0 == 0) "reset and feedback"
  let swaps ← getOk (parseQASM
    "qubit[3] q; bit[3] b; x q[0]; cx q[0],q[1]; cswap q[0],q[1],q[2];
     ccx q[0],q[2],q[1]; rx(pi) q[0]; b = measure q;")
  let (_, bits) ← getOk ((StateVector.machine (fun _ => 0.5)).run swaps)
  expect (bits == [false, true, true]) "controls"
  rejects ((StateVector.machine (fun _ => 0.5) 1).run pair) "simulator limit"
  let huge ← getOk (parseQASM "qubit[1000000000] q; x q[0];")
  rejects ((StateVector.machine (fun _ => 0.5)).run huge) "state vector allocation"

private def testGates : IO Unit := do
  let code := Gate.all.map fun g =>
    Instruction.op (.gate g (List.replicate g.parameters (-0.125)) (List.range g.arity))
  roundTrip (← getOk (Circuit.validate ⟨3, 0, code, []⟩))
  let p ← getOk (parseQASM "qubit q; rx(1 + 2*3 - 5/2) q; ry(-(1+2)*.5) q;")
  expect (p.circuit.code == [.op (.gate .rx [5] [0]), .op (.gate .ry [-1.5] [0])]) "precedence"
  for (expr, angle) in [("(1/2)*2*pi", 0.0), ("5/2", 2.0), ("5.0/2", 2.5),
      ("5/2e0", 2.5), ("-5/2", -3.0), ("5/(-2)", -3.0), ("pi/2", 1.5707963267948966),
      ("9007199254740993-9007199254740992", 1.0)] do
    let program ← getOk (parseQASM s!"qubit q; rx({expr}) q;")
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
  rejects (parseQIR externalIR) "implicit downgrade to legacy QIR"
  let p ← getOk (parseQIR externalIR .legacy)
  expect (p.circuit == ⟨2, 1, [.measure 0 0, .branch 0 [.gate .x [] [1]] []], [0]⟩) "recover CFG"
  roundTripQIR p
  let src := renderQIR (← getOk bell.validate)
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
    rejects (parseQIR (src.replace a b)) s!"{a} -> {b}"
  let hDecl := "declare void @__quantum__qis__h__body(ptr)"
  for replacement in ["", hDecl ++ " #1", hDecl ++ " \"irreversible\"", hDecl ++ " #8",
      hDecl.replace "ptr" "double", hDecl ++ "\n" ++ hDecl] do
    rejects (parseQIR (src.replace hDecl replacement)) replacement
  discard (getOk (parseQIR (src ++ "\ndeclare void @__quantum__qis__mz__body_extra(ptr)\n")))
  let tupleSrc := src.replace "array_record_output" "tuple_record_output"
  expect ((← getOk (parseQIR tupleSrc)).circuit == bell) "tuple runtime declaration"
  for (input, signature) in [(src, "void @__quantum__rt__initialize(ptr)"),
      (src, "void @__quantum__rt__array_record_output(i64, ptr)"),
      (tupleSrc, "void @__quantum__rt__tuple_record_output(i64, ptr)"),
      (src, "void @__quantum__rt__result_record_output(ptr, ptr)")] do
    let decl := "declare " ++ signature
    expect (input.contains decl) s!"missing fixture declaration {decl}"
    for replacement in ["", decl.replace "void" "i1", decl.replace "ptr" "i64",
        decl ++ " #8", decl ++ "\n" ++ decl] do
      rejects (parseQIR (input.replace decl replacement)) s!"invalid runtime declaration {decl}"
  let guarded ← getOk (parseQASM "qubit q; bit b=measure q; if (b) h q; else x q;")
  let branchIR := renderQIR guarded
  let rtReadDecl := "declare i1 @__quantum__rt__read_result(ptr readonly)"
  expect (branchIR.contains rtReadDecl) "missing runtime read fixture"
  for replacement in ["", rtReadDecl.replace "i1" "void", rtReadDecl.replace "ptr" "i64"] do
    rejects (parseQIR (branchIR.replace rtReadDecl replacement)) "invalid runtime read declaration"
  let readQIS := branchIR.replace "@__quantum__rt__read_result" "@__quantum__qis__read_result__body"
  let readDecl := "declare i1 @__quantum__qis__read_result__body(ptr readonly)"
  expect (readQIS.contains readDecl) "missing QIS read fixture"
  expect ((← getOk (parseQIR readQIS)).circuit == guarded.circuit) "QIS read declaration"
  for replacement in ["", readDecl.replace "i1" "void", readDecl ++ " #1"] do
    rejects (parseQIR (readQIS.replace readDecl replacement)) "invalid QIS read declaration"
  for sym in ["h", "x"] do
    let decl := s!"declare void @__quantum__qis__{sym}__body(ptr)"
    rejects (parseQIR (branchIR.replace decl (decl ++ " #1"))) "irreversible operation in arm"
  let withFlag := fun (behavior : Nat) (data : String) =>
    (src.replace "!0, !1, !2, !3" "!0, !1, !2, !3, !4") ++
      "\n!4 = !{i32 " ++ toString behavior ++ ", !\"extra\", " ++ data ++ "}\n"
  for merge in [1, 3, 4, 8, 9] do
    rejects (parseQIR (withFlag merge "i32 1")) "unsupported module flag behavior"
  for merge in [2, 7] do discard (getOk (parseQIR (withFlag merge "i32 1")))
  for merge in [5, 6] do discard (getOk (parseQIR (withFlag merge "!{i32 1}")))
  rejects (parseQIR (withFlag 5 "!42")) "missing flag node"
  discard (getOk (parseQIR (withFlag 6 "!5" ++ "!5 = !{i32 1}\n")))
  let withSpaces := ("source_filename = \"a; b\"\n" ++ src).replace ", i1 false" ",\ti1 false"
  expect ((← getOk (parseQIR withSpaces)).circuit == bell) "quoted semicolons and metadata whitespace"
  let line0 := "  call void @__quantum__rt__result_record_output(ptr null, ptr @out0)"
  let line1 := "  call void @__quantum__rt__result_record_output(ptr inttoptr (i64 1 to ptr), ptr @out1)"
  let swapped := src.replace (line0 ++ "\n" ++ line1) (line1 ++ "\n" ++ line0)
  expect (swapped != src) "output-record fixture matches the writer"
  expect ((← getOk (parseQIR swapped)).circuit == bell) "LLVQM label order"
  let labeled := swapped.replace "\"llvqm\"" "\"labeled\""
  let labeled := (labeled.replace "c\"out0" "c\"c_0").replace "c\"out1" "c\"c_1"
  let labeled := (labeled.replace "[5 x i8]" "[4 x i8]").replace
    "@out = internal constant [4 x i8] c\"out" "@out = internal constant [2 x i8] c\"c"
  expect ((← getOk (parseQIR labeled)).circuit == bell) "indexed labeled output order"
  rejects (parseQIR (labeled.replace "c\"c_1" "c\"x_1")) "unknown indexed label"
  rejects (parseQIR (labeled.replace "i64 2, ptr @out" "i64 1, ptr @out")) "wrong output group size"
  let ordered ← getOk (parseQIR (swapped.replace "\"llvqm\"" "\"ordered\""))
  expect (ordered.circuit.outputs == [1, 0]) "ordered schema uses record order"
  let originalCalls := "  call void @__quantum__rt__array_record_output(i64 2, ptr @out)\n" ++
    line0 ++ "\n" ++ line1
  let orderedSource := fun (records : List (String × String)) => Id.run do
    let mut calls := ""
    let mut globals := ""
    for ((name, arg), i) in records.zipIdx do
      calls := calls ++ s!"  call void @__quantum__rt__{name}_record_output({arg}, ptr @label{i})\n"
      let label := s!"label{i}"
      globals := globals ++ s!"@{label} = internal constant [{label.length + 1} x i8] c\"{label}\\00\"\n"
    return globals ++ ((src.replace originalCalls calls).replace "\"llvqm\"" "\"ordered\"") ++
      "\ndeclare void @__quantum__rt__tuple_record_output(i64, ptr)\n"
  expect (src.contains originalCalls) "ordered container fixture matches the writer"
  let array := fun (n : Nat) => ("array", s!"i64 {n}")
  let tuple := fun (n : Nat) => ("tuple", s!"i64 {n}")
  let r0 := ("result", "ptr null")
  let r1 := ("result", "ptr inttoptr (i64 1 to ptr)")
  let resultAndTuple := [r1, tuple 2, r0, r1]
  rejects (parseQIR (orderedSource (array 2 :: resultAndTuple))) "ordered array mixing a result and a tuple"
  rejects (parseQIR (orderedSource [array 2, tuple 1, r0, tuple 2, r1, r0]))
    "ordered array with different tuple types"
  rejects (parseQIR (orderedSource [array 2, tuple 1, r0])) "incomplete ordered output"
  for records in [tuple 2 :: resultAndTuple, resultAndTuple,
      [array 2, tuple 1, r1, tuple 1, r0, r1],
      [array 3, array 0, array 1, r1, array 2, r0, r1]] do
    let p ← getOk (parseQIR (orderedSource records))
    expect (p.circuit.outputs == [1, 0, 1]) "ordered container leaves keep their record order"
  let high ← getOk (parseQASM "qubit[9223372036854775809] q; x q[9223372036854775808];")
  let signed := (renderQIR high).replace "i64 9223372036854775808" "i64 -9223372036854775808"
  expect ((← getOk (parseQIR signed)).circuit == high.circuit) "llvm-dis signed spelling"
  rejects (parseQIR ((renderQIR p).replace "adaptive_profile" "base_profile")) "feedback in base profile"
  rejects (parseQIR (externalIR.replace "br i1 %0" "br i1 %1") .legacy) "mismatched SSA value"
  rejects (parseQIR (externalIR.replace "%Qubit* null" "%Result* null") .legacy) "wrong pointer type"

private def testExpansion : IO Unit := do
  let openProgram ← getOk (OpenQASM.parse "qubit[4] q; h q; reset q;")
  rejects (openProgram.lowerWithLimit 7) "cumulative expansion limit"
  discard (getOk (openProgram.lowerWithLimit 8))
  let phasedBroadcast ← getOk (OpenQASM.parse "qubit[4] q; U(pi, 0, 0) q;")
  rejects (phasedBroadcast.lowerWithLimit 7) "broadcast phase counts towards expansion limit"
  expect ((← getOk (phasedBroadcast.lowerWithLimit 8)).circuit.code.length == 8) "phase per broadcast wire"
  for src in ["qubit[5] q; h q;", "qubit[5] q; reset q;", "qubit[5] q; measure q;",
      "qubit[5] q; bit[5] b = measure q;", "qubit[5] q; barrier;", "qubit[5] q; barrier q;",
      "qubit[2] q; bit b=measure q[0]; if(b) h q; else x q;",
      "qubit[2] q; bit[2] c=measure q; output bit[2] out; out=c;"] do
    rejects ((← getOk (OpenQASM.parse src)).lowerWithLimit 4) src
  for src in ["qubit[1000000000] q; bit c; c=measure q;", "qubit[1000000000] q; cx q;",
      "output bit[1000000000] out;", "qubit[1000000000] q; h q;"] do
    rejects (parseQASM src) src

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
    rejects (parseQASM src) src
  let pragmaTest ← getOk (parseQASM "qubit q;\r\npragma\tllvqm no_outputs\r\nx q; measure q;")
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
  for src in ["", "llq 3", "llq 1 extra", source ++ "\n?", source ++ "\nqubit x",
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
  expect ((← getOk (parseQIR (← getOk (irToQIR source)))).circuit == bell) "IR to QIR"
  expect ((← getOk (parseQASM (← getOk (irToOpenQASM source)))).circuit == bell) "IR to QASM"
  let impQIR ← getOk (qirToIR (← IO.FS.readFile "examples/bell.ll"))
  let impQASM ← getOk (openQASMToIR (← IO.FS.readFile "examples/bell.qasm"))
  expect ((← getOk (← getOk (fromIR impQIR)).lower).circuit == bell &&
    (← getOk (← getOk (fromIR impQASM)).lower).circuit == bell)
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
      "qubit q; bit b=measure q; if (b) x q;",
      "qubit[9223372036854775809] q; x q[9223372036854775808];"] do
    rejects (OpenQASM.readIR src) s!"unrepresentable static IR {src}"
  let reversed ← getOk ({bell with outputs := [1, 0]} : Circuit).validate
  let imported ← getOk (QIR.readIR (renderQIR reversed))
  expect (imported.program.outputs == [1, 0]) "QIR recording order determines LLQ readout"
  let sparse ← getOk (OpenQASM.readIR
    "qubit[2] q; bit[8] tmp; output bit[2] out; out[1]=measure q[0]; out[0]=measure q[1];")
  expect (sparse.program.publicWires == [1, 0]) "OpenQASM output order determines LLQ readout"
  for outputs in [[0], [0,0], [1,0,1], []] do
    let p ← getOk ({bell with outputs} : Circuit).validate
    let restored ← getOk (QIR.readIR (renderQIR p))
    expect (restored.program.readout.isSome) "QIR private or copied outputs use LLQ 2"
    expect ((← getOk restored.lower).circuit == p.circuit) "QIR preserves terminal measurement and projection"

private def getDynamic (input : Except String IR.Dynamic.CheckedInput) : IO IR.Dynamic.Module := do
  match ← getOk input with
  | .dynamic m => return m
  | .static _ => throw (IO.userError "expected a dynamic LLQ module")

private def testDynamicIR : IO Unit := do
  let source ← IO.FS.readFile "examples/feedback.ll"
  let m ← getDynamic (QIR.readCheckedIR source)
  rejects (QIR.readCheckedIR (source.replace "\"backwards_branching\", i2 0" "\"backwards_branching\", i2 1"))
    "enabled backward branching in QIR"
  rejects (QIR.readCheckedIR (source.replace "\"backwards_branching\", i2 0" "\"backwards_branching\", i1 0"))
    "wrong width for the backward branching capability"
  rejects (QIR.readCheckedIR (source.replace "\"multiple_return_points\", i1 false" "\"multiple_return_points\", i1 true"))
    "enabled multiple return points in QIR"
  let expected : Circuit :=
    ⟨2, 3, [.op (.gate .h [] [0]), .measure 0 0, .branch 0 [.gate .x [] [1]] [.gate .z [] [1]],
      .op (.reset 0), .measure 0 1, .branch 1 [.gate .x [] [1]] [], .measure 1 2], [2, 1, 2]⟩
  let p ← getOk m.lower
  expect (p.circuit == expected) "overwrite resolves branch operands and final readout at their use sites"
  let fromText ← getOk ((IR.Dynamic.Module.parse m.render).mapError IR.Dynamic.Diagnostic.text)
  expect (decide (fromText.program = m.program)) "dynamic LLQ canonical round trip"
  let qir ← getDynamic (QIR.readCheckedIR (← getOk m.toQIR).render)
  let qasm ← getDynamic (OpenQASM.readCheckedIR (← getOk m.toOpenQASM).render)
  for reimport in [qir, qasm] do
    let program ← getOk reimport.lower
    expect (program.circuit == expected) "dynamic feedback and projection survive adapter round trip"
    for sample in [0.25, 0.75] do
      let sim := StateVector.machine fun i => if i == 0 then sample else 0.5
      let (state, outputs) ← getOk (sim.run program)
      let first : Bool := sample < 0.5
      expect (outputs == [first, false, first] && state.probabilityOne 0 == 0)
        "expected feedback, reset and ordered correlated readout"
      expect (state.probabilityOne 1 == if first then 1 else 0) "expected retained data qubit"

  let exact := "OPENQASM 3.0; include \"stdgates.inc\"; qubit[2] q; bit flag;
    output bit[1] arr; output bit copy; h q[0]; flag = measure q[0];
    if (!flag) { rz(pi/3 + 0.1) q[1]; } else { p(-pi/7) q[1]; }
    reset q[0]; arr[0] = flag; copy = flag;"
  let original ← getDynamic (OpenQASM.readCheckedIR exact)
  expect (original.render.contains "1/10+pi/3" && original.render.contains "-pi/7")
    "exact angles in both branch arms"
  let restored ← getDynamic (OpenQASM.readCheckedIR (← getOk original.toOpenQASM).render)
  expect (decide (restored.program = original.program)) "OpenQASM preserves exact angles and typed outputs"
  let expected ← getOk original.lower
  let binary ← getOk (original.toOpenQASM [] true)
  let restored ← getDynamic (OpenQASM.readCheckedIR binary.render true)
  let qir ← getDynamic (QIR.readCheckedIR (← getOk original.toQIR).render)
  for reimport in [restored, qir] do
    expect ((← getOk reimport.lower).circuit == expected.circuit)
      "binary64 preserves branch-local dyadics"

  let colliding ← getOk ((IR.Dynamic.Module.parse
    "llq 3\nqubit q0\nqubit q1\nmeasure q0 0\nif 0\ngate x q1\nelse\ngate z q1\nend\nreadout\noutput x bit 0\n"
    ).mapError IR.Dynamic.Diagnostic.text)
  let generated ← getOk colliding.toOpenQASM
  expect (!generated.standardInclude) "gate helper definitions for colliding output"
  let reimport ← getDynamic (OpenQASM.readCheckedIR generated.render)
  expect (decide (reimport.program.outputs = colliding.program.outputs))
    "resolve standalone gate definitions in both arms"

  let privateOnly ← getDynamic (OpenQASM.readCheckedIR
    "OPENQASM 3.0; qubit q; measure q; reset q;")
  let restored ← getDynamic (OpenQASM.readCheckedIR (← getOk privateOnly.toOpenQASM).render)
  expect (decide (restored.program = privateOnly.program)) "private-only dynamic readout"
  let indexed := "OPENQASM 3.0; const int i = 1; qubit[2] q; bit b;
    b = measure q[0]; if (b) { reset q[i]; barrier q[i], q[0]; } reset q[i - 1];"
  for binary in [false, true] do
    let m ← getDynamic (OpenQASM.readCheckedIR indexed binary)
    expect ((← getOk m.lower).circuit.code ==
      [.measure 0 0, .branch 0 [.reset 1, .barrier [1, 0]] [], .op (.reset 0)])
      "resolve static indices in ordered reset and barrier operations"
  rejects (OpenQASM.readCheckedIR "qubit q; bit b = measure q; if (b) { if (b) x q; }")
    "nested OpenQASM feedback"
  rejects (OpenQASM.readCheckedIR "qubit q; bit b = measure q; if (b) { b = measure q; }")
    "conditional OpenQASM measurement"

private def testBinaryOpenQASMElaboration : IO Unit := do
  for declarations in ["", "const int unused = 1; "] do
    let source := "OPENQASM 3.0; " ++ declarations ++ "qubit q; rx((1e20 + 1.0) - 1e20) q;"
    let exact ← getOk (OpenQASM.readCheckedIR source)
    let binary ← getOk (OpenQASM.readCheckedIR source true)
    expect (exact.render.contains "gate rx 1 q0" && binary.render.contains "gate rx 0 q0")
      "binary64 arithmetic is independent of an unused static declaration"
    let nonfinite := "OPENQASM 3.0; " ++ declarations ++ "qubit q; rx(1e309 - 1e309) q;"
    rejects (OpenQASM.readCheckedIR nonfinite true) "non-finite binary64 literal"
    rejects (OpenQASM.readBinaryIR nonfinite) "non-finite binary64 literal through static API"
  let dynamic := "OPENQASM 3.0; gate staged(a) t { rx((a + 1.0) - a) t; }
    qubit q; bit b = measure q; if (b) staged(100000000000000000000) q;"
  let m ← getDynamic (OpenQASM.readCheckedIR dynamic true)
  expect ((← getOk m.lower).circuit.code == [.measure 0 0, .branch 0 [.gate .rx [0] [0]] []])
    "binary64 rounding applies inside gate bodies within branches"

private def testDynamicCLI : IO Unit := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "expected an executable directory")
  let cli := bin / (if System.Platform.isWindows then "llvqm.exe" else "llvqm")
  let run := fun (args : Array String) (input : Option String) =>
    IO.Process.output {cmd := cli.toString, args} input
  for (format, source) in [("qasm", "examples/feedback.qasm"), ("qir", "examples/feedback.ll")] do
    let imported ← run #["to-ir", source] none
    expect (imported.exitCode == 0 && imported.stdout.startsWith "llq 3\n") imported.stderr
    let inspected ← run #["inspect-ir", "-"] (some imported.stdout)
    expect (inspected.exitCode == 0 && inspected.stdout.contains "LLVQM IR 3") inspected.stderr
    let verified ← run #["verify", "-"] (some imported.stdout)
    expect (verified.exitCode == 0) verified.stderr
    let exported ← run #[if format == "qasm" then "to-qasm" else "to-qir", "-"] (some imported.stdout)
    expect (exported.exitCode == 0) exported.stderr
    let restored ← run #["to-ir", "--from", format, "-"] (some exported.stdout)
    expect (restored.exitCode == 0 && restored.stdout == imported.stdout) restored.stderr
    for cmd in ["opt", "to-qiskit"] do
      let rejected ← run #[cmd, "-"] (some imported.stdout)
      expect (rejected.exitCode != 0 && rejected.stderr.contains "does not support llq 3")
        "unsupported consumers diagnose dynamic LLQ"
  for (source, message) in [
      ("# comment\nllq 3\nqubit q\n\nif 0\nend\nreadout\n", "-:5: error: branch reads"),
      ("llq 3\nqubit q\nmeasure q 0\nif 0\nreset z\nend\nreadout\n", "-:5: error: unknown wire"),
      ("llq 3\nqubit q\nmeasure q 0\nif 0\ngate z z\nend\nreadout\n", "-:5: error: unknown wire"),
      ("llq 3\ntheory T\nqubit q\nmeasure q 0\nif 0\nelse\ngate h q\nend\nreadout\n",
        "-:7: error: unproved requirement for h"),
      ("llq 3\nqubit q\nmeasure q 0\nreadout\noutput r bit 1\n", "-:5: error: output reads"),
      ("llq 3\nqubit q\nmeasure q\nreadout\n", "-:3: error: invalid statement")] do
    let rejected ← run #["verify", "-"] (some source)
    expect (rejected.exitCode != 0 && rejected.stderr.contains message) rejected.stderr
  let input := "llq 3\nqubit q\ngate x q\nmeasure q 0\nreadout\noutput r bit 0\n"
  let normalized ← run #["to-ir", "-"] (some input)
  expect (normalized.exitCode == 0 && normalized.stdout ==
    "llq 2\nqubit q\ngate x q\nmeasure q\nreadout\noutput r bit 0\n")
    "terminal ordered input canonically stays static"

private def testOptimizerCLI : IO Unit := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "expected an executable directory")
  let cli := bin / (if System.Platform.isWindows then "llvqm.exe" else "llvqm")
  let run := fun (args : Array String) (input : Option String) =>
    IO.Process.output {cmd := cli.toString, args} input
  let qasm := "qubit[2] q; bit[2] b; x q[0]; x q[0]; x q[0]; x q[1]; b = measure q;"
  let imported ← run #["to-ir", "--from", "qasm", "-"] (some qasm)
  expect (imported.exitCode == 0) imported.stderr
  let listing ← run #["opt", "--print-passes"] none
  expect (listing.exitCode == 0 && listing.stdout == "cancel-x\ncancel-cx\ncancel-ccx\n") "pass list"
  let verified ← run #["verify", "-"] (some imported.stdout)
  expect (verified.exitCode == 0 && verified.stdout.isEmpty && verified.stderr.isEmpty) "verify stdin"

  let optimized ← run #["opt", "--passes=cancel-x,cancel-x", "--verify-each", "--time-passes",
    "--print-ir-before-all", "--print-ir-after-all", "-"] (some imported.stdout)
  expect (optimized.exitCode == 0) optimized.stderr
  expect (optimized.stderr.contains "IR before pass 1 (cancel-x)" &&
    optimized.stderr.contains "IR after pass 2 (cancel-x)" &&
    optimized.stderr.contains "verify after pass 2 (cancel-x):") "per-pass trace and timing"
  let optimizedIR ← getOk (fromIR optimized.stdout)
  let original ← getOk (fromIR imported.stdout)
  expect (decide ({optimizedIR.program with code := original.program.code} = original.program) &&
    decide (optimizedIR.program.code = [⟨.x, [], [0]⟩, ⟨.x, [], [1]⟩])) "cancel only matching X pairs"
  let qir ← run #["to-qir", "-"] (some optimized.stdout)
  expect (qir.exitCode == 0 && decide ((← getOk (QIR.readIR qir.stdout)).program =
    { optimizedIR.program with readout := none })) "optimized QIR round trip"

  IO.FS.withTempDir fun dir => do
    let input := dir / "input.llq"
    let output := dir / "output.llq"
    IO.FS.writeFile input imported.stdout
    let verified ← run #["verify", input.toString] none
    expect (verified.exitCode == 0) verified.stderr
    let result ← run #["opt", input.toString, "--passes=cancel-x", "-o", output.toString] none
    expect (result.exitCode == 0 && result.stdout.isEmpty &&
      (← IO.FS.readFile output) == optimized.stdout) "optimized file output"

  for (source, diagnostic) in [
      (qasm, "-:1: error: expected llq 1"),
      ("# comment\r\n\r\nllq 1\r\n\r\ngate x missing\r\n", "-:5: error: unknown wire"),
      ("llq 1\nqubit q\ngate x q\ngate h q\n\nmeasure missing\n", "-:6: error: unknown measurement"),
      ("llq 1\n# comment\n\nwrong statement\n", "-:4: error: invalid statement"),
      ("llq 1\ntheory T\nqubit q\n# comment\ngate h q\n", "-:5: error: unproved requirement for h") ] do
    for command in ["verify", "opt"] do
      let result ← run #[command, "-"] (some source)
      expect (result.exitCode == 1 && result.stdout.isEmpty && result.stderr.contains diagnostic) result.stderr
  let unknown ← run #["opt", "--passes=cancel-x,missing", "-"] (some imported.stdout)
  expect (unknown.exitCode == 2 && unknown.stdout.isEmpty &&
    unknown.stderr.contains "unknown pass 'missing'") "unknown pass diagnostic"
  let symbolic := "llq 1\nangle t\nqubit q\ngate rz t q\nmeasure q\n"
  let result ← run #["opt", "--passes=cancel-x", "-"] (some symbolic)
  expect (result.exitCode == 0 && result.stdout == symbolic) "symbolic angles survive optimization"
  let exactQasm := "OPENQASM 3.0; include \"stdgates.inc\"; qubit q; " ++
    "p(pi/7 + 0.1e-1) q; rz(-3/2) q; U(2*pi, 0, 0) q;"
  let result ← run #["to-ir", "--from", "qasm", "--exact-qasm", "-"] (some exactQasm)
  let expected := "llq 1\nqubit q0\ngate p 1/100+pi/7 q0\ngate rz -2 q0\n" ++
    "gate gphase pi\ngate U 2*pi 0 0 q0\n"
  expect (result.exitCode == 0 && result.stdout == expected) s!"exact OpenQASM {result.stderr}"
  let piGate := "OPENQASM 3.0; qubit q; p(pi/7) q;"
  let exactModule ← getOk (OpenQASM.readExactIR piGate)
  let numericModule ← getOk (OpenQASM.readBinaryIR piGate)
  expect (exactModule.program.needs.contains .cyclotomic &&
    !numericModule.program.needs.contains .cyclotomic) "formal pi infers the cyclotomic law"
  let nonlinear ← run #["to-ir", "--from", "qasm", "--exact-qasm", "-"]
    (some "OPENQASM 3.0; qubit q; p(pi*pi) q;")
  expect (nonlinear.exitCode != 0 && nonlinear.stderr.contains "product of pi terms")
    "reject non-affine exact OpenQASM angles"
  let cxHeader := "llq 1\nqubit a\nqubit b\n"
  let readout := "measure b\nmeasure a\n"
  let cx := "gate cx a b\n"
  let reversedCx := "gate cx b a\n"
  let result ← run #["opt", "--passes=cancel-cx", "--verify-each", "-"]
    (some (cxHeader ++ cx ++ cx ++ cx ++ reversedCx ++ readout))
  expect (result.exitCode == 0 && result.stdout == cxHeader ++ cx ++ reversedCx ++ readout)
    "cancel identical CX pairs, preserving control direction and readout order"
  let dependent := cxHeader ++ "gate x a\n" ++ cx ++ cx ++ "gate x a\n" ++ readout
  let forward ← run #["opt", "--passes=cancel-cx,cancel-x", "--verify-each", "-"] (some dependent)
  let backward ← run #["opt", "--passes=cancel-x,cancel-cx", "--verify-each", "-"] (some dependent)
  expect (forward.exitCode == 0 && forward.stdout == cxHeader ++ readout) "CX cancellation exposes an X pair"
  expect (backward.exitCode == 0 && backward.stdout == cxHeader ++ "gate x a\ngate x a\n" ++ readout)
    "pass order matters"
  for name in ["bell", "inferred", "coefficients", "rotations"] do
    let source ← IO.FS.readFile s!"examples/{name}.llq"
    let canonical := toIR (← getOk (fromIR source))
    let unchanged ← run #["opt", "--passes=cancel-x,cancel-cx", "--verify-each", "-"] (some source)
    expect (unchanged.exitCode == 0 && unchanged.stdout == canonical) s!"example round trip {name}"
  let ccxHeader := cxHeader ++ "qubit c\n"
  let ccx := "gate ccx a b c\n"
  let distinct := "gate ccx a c b\n"
  let checkedCCX ← run #["opt", "--passes=cancel-ccx", "--verify-each", "-"]
    (some (ccxHeader ++ ccx ++ ccx ++ ccx ++ distinct ++ readout))
  expect (checkedCCX.exitCode == 0 && checkedCCX.stdout == ccxHeader ++ ccx ++ distinct ++ readout)
    "cancel identical CCX pairs with the same ordered operands"
  let long := "llq 1\nqubit q\n" ++ String.join (List.replicate 32768 "gate x q\n") ++ "measure q\n"
  let result ← run #["opt", "--passes=cancel-x", "--verify-each", "-"] (some long)
  expect (result.exitCode == 0 && result.stdout == "llq 1\nqubit q\nmeasure q\n") "large gate stream"

private def testRules : IO Unit := do
  let source := r#"{
    "schema_version": 1, "name": "cancel-full-phase",
    "wires": ["q"], "angles": ["a", "b"],
    "requires": ["phase", "cyclotomic"],
    "angle_equalities": [{"lhs": "a+b", "rhs": "2*pi"}],
    "lhs": [{"gate": "p", "angles": ["a"], "wires": ["q"]},
            {"gate": "p", "angles": ["b"], "wires": ["q"]}],
    "rhs": []
  }"#
  let checked ← getOk (IR.Rule.parse source)
  let rule := checked.rule
  let decoded ← getOk (IR.Rule.parse checked.render)
  expect (decide (decoded.rule = rule)) "rule JSON round trip"
  let result := rule.instantiate (· + 3) (fun s =>
    if s == "a" then [⟨1/2, "pi"⟩] else [⟨3/2, "pi"⟩]) rule.lhs
  expect (decide (result = [⟨.p, [[⟨1/2, "pi"⟩]], [3]⟩, ⟨.p, [[⟨3/2, "pi"⟩]], [3]⟩]))
    "instantiate with exact pi and a nonlocal wire"
  let cx : IR.Rule := {
    name := "cancel-cx"
    wires := ["control", "target"]
    lhs := [⟨.cx, [], [0, 1]⟩, ⟨.cx, [], [0, 1]⟩]
    rhs := [] }
  let cx ← getOk cx.validate
  let controlFirst := cx.rule.instantiate (fun i => if i == 0 then 7 else 2) (fun _ => []) cx.rule.lhs
  expect ((controlFirst.map IR.Call.wires) == [[7, 2], [7, 2]]) "ordered control and target"
  rejects (IR.Rule.parse (source.replace "\"schema_version\": 1" "\"schema_version\": 2"))
    "unknown rule version"
  rejects (IR.Rule.parse (source.replace "\"rhs\": []" "\"rhs\": [], \"proof_status\": \"certified\""))
    "unrecognized certificate fields"
  rejects (IR.Rule.parse (source.replace "\"a\", \"b\"" "\"a\", \"b\", \"unbound\""))
    "uncaptured angle declaration"
  rejects (IR.Rule.parse (source.replace "2*pi" "6.283185307179586")) "decimal rule angle"
  rejects ({ rule with requires := [] }.validate) "missing phase requirement"
  rejects ({ cx.rule with rhs := [⟨.cx, [], [0, 0]⟩] }.validate) "repeated gate operand"
  rejects ({ cx.rule with rhs := [⟨.x, [], [2]⟩] }.validate) "undeclared replacement wire"
  rejects ({ cx.rule with rhs := [⟨.p, [[⟨1/2, "pi"⟩]], [0]⟩], requires := [.phase] }.validate)
    "exact pi requires the cyclotomic law"

private def testCorpusRewrite : IO Unit := do
  let header := "llq 1\nangle theta\nqubit control\nqubit target\n"
  let source := header ++ "gate rz pi/4 target\ngate rz -1/3 target\ngate rz theta target\n" ++
    "gate rz pi control\ngate cx control target\ngate rz 1/7 target\nmeasure target\nmeasure control\n"
  let module ← getOk (fromIR source)
  let original := module.program
  let (optimized, trace) := IR.Rule.rewriteRz original
  let result ← getOk optimized.validate
  let expected := source.replace "gate rz pi/4 target\ngate rz -1/3 target\ngate rz theta target\n"
    "gate rz pi/4+-1/3+theta target\n"
  expect (result.render == expected && trace.map IR.Rule.RzStep.position == [0, 0])
    "same-wire RZ run merges rational, pi and symbolic terms"
  expect (optimized.assumptions == original.assumptions && optimized.outputs == original.outputs)
    "coefficient assumptions and readout remain equal"
  let replayed ← getOk (IR.Rule.replayRz original trace)
  expect (decide (replayed = optimized)) "recorded rewrite replay"
  expect (IR.Rule.rewriteRz optimized).2.isEmpty "no remaining adjacent RZ pairs"
  match trace with
  | first :: rest =>
    let corrupted := { first with wire := 0 }
    rejects (IR.Rule.replayRz original (corrupted :: rest)) "mismatched trace wire"
  | [] => throw (IO.userError "expected a nonempty rewrite trace")
  let rotation : IR.Call := ⟨.rz, [[⟨1/8, ""⟩]], [0]⟩
  let long : IR.Program := { qubits := ["q"], code := List.replicate 4096 rotation }
  let (merged, compact) := IR.Rule.rewriteRz long
  expect (compact.length == 4095 && (compact.filter (·.first.isSome)).length == 1) "linear rewrite trace"
  expect (decide ((← getOk (IR.Rule.replayRz long compact)) = merged)) "long compact trace replays"

private def testWideIR : IO Unit := do
  let width := 8192
  let wires := (List.range width).map (fun i => s!"q{i}")
  let source := String.intercalate "\n" <| ["llq 1"] ++ wires.map ("qubit " ++ ·) ++
    wires.map ("gate x " ++ ·) ++ wires.reverse.map ("measure " ++ ·)
  let m ← getOk (IR.Module.parse source)
  expect (m.program.qubits == wires && m.program.outputs == (List.range width).reverse)
    "indexed declarations and measurements preserve order"
  expect (m.program.code.map IR.Call.wires == (List.range width).map List.singleton)
    "indexed gate operands preserve wire numbers"
  let outputs := (List.range width).map fun i => s!"output b{i} bit {i}"
  let named := source.replace "llq 1" "llq 2" ++ "\nreadout\n" ++ String.intercalate "\n" outputs
  let namedIR ← getOk (IR.Module.parse named)
  expect (namedIR.program.publicWires == (List.range width).reverse) "indexed public outputs preserve declaration order"
  rejects (IR.read (named ++ "\noutput b0 bit 0")) "duplicate indexed public name"

private def testQASMRoundTripLimit : IO Unit := do
  let calls := String.join (List.replicate 33333 "gate U 0 0 0 q\n")
  let fits ← getOk (IR.Module.parse ("llq 1\nqubit q\n" ++ calls))
  let qasm ← getOk fits.toOpenQASM
  expect ((← getOk (OpenQASM.readIR qasm.render)).program.code.length == 99999)
    "OpenQASM round trip at the import limit"
  let exceeds ← getOk (IR.Module.parse ("llq 1\nqubit q\nqubit spare\n" ++ calls))
  rejects exceeds.toOpenQASM "OpenQASM output beyond the round-trip limit"

private def testOpenQASMReadout : IO Unit := do
  let source := "qubit[2] wire; output bit q; output bit[1] pair; bit tmp;
    h wire[0]; h wire[1]; tmp = measure wire[0]; measure wire[1]; pair[0] = tmp; q = tmp;"
  let m ← getOk (OpenQASM.readIR source)
  expect (m.render.startsWith "llq 2\n" && m.program.outputs == [0,1] && m.program.publicSlots == [0,0])
    "terminal measurements are independent of the public result addresses"
  expect (decide (m.program.outputRegisters = [⟨"q", none, [0]⟩, ⟨"pair", some 1, [0]⟩]))
    "a scalar result and a singleton array have distinct shapes"
  let saved ← getOk (IR.Module.parse m.render)
  let output ← getOk saved.toOpenQASM
  let imported ← getOk (OpenQASM.readIR output.render)
  expect (decide (imported.program = saved.program)) "named and discarded measurements survive file serialization"
  let p ← getOk imported.lower
  for publicSample in [0.1, 0.9] do
    for privateSample in [0.1, 0.9] do
      let rng := fun draw => if draw == 0 then publicSample else privateSample
      let (state, results) ← getOk ((StateVector.machine rng).run p)
      let bit := decide (publicSample < 0.5)
      expect (results == [bit,bit]) "copied bits are correlated"
      let expected := if privateSample < 0.5 then 1 else 0
      expect (((state.probabilityOne 1) - expected).abs < 1e-12) "discarded measurement still collapses the wire"
  let viaQIR ← getOk (QIR.readIR (← getOk imported.toQIR).render)
  expect ((← getOk viaQIR.lower).circuit == p.circuit) "exported QIR retains copies and private measurements"
  let reserved ← getOk (fromIR "llq 2\nqubit q\nmeasure q\nreadout\noutput if bit 0\n")
  rejects reserved.toOpenQASM "a reserved OpenQASM output name"
  rejects reserved.toBinaryOpenQASM "a reserved binary64 OpenQASM output name"
  rejects (OpenQASM.readIR "qubit q; output bit if; if = measure q;") "a reserved parsed output name"
  rejects (OpenQASM.readIR
    "const uint N = 1; qubit q; output bit[N] measure; measure[0] = measure q;")
    "a reserved output name in static syntax"
  rejects (fromIR "llq 1\nqubit q\nmeasure q\nreadout\noutput b bit 0\n") "named readout with a version 1 header"
  rejects (fromIR "llq 2\nqubit q\nmeasure q\nreadout\noutput b bit 1\n") "an unwritten public slot"
  rejects (fromIR "llq 2\nqubit q\nmeasure q\nreadout\noutput b bit[1] 0 0\n") "an inconsistent output width"

private def testStaticOpenQASM : IO Unit := do
  for parse in [OpenQASM.readIR, OpenQASM.readBinaryIR] do
    for source in ["qubit q; x() q;", "gate bitflip t { x() t; } qubit q; bitflip() q;"] do
      let m ← getOk (parse source)
      expect (decide (m.program.code = [⟨.x, [], [0]⟩])) "empty gate argument list"
    rejects (parse "qubit q; rx() q;") "empty argument list for a parameterized gate"
  for count in [1, 2, 3] do
    let wires := String.intercalate "," ((List.range (count + 1)).map fun i => s!"q[{i}]")
    for controls in [:2^count] do
      let prepare := String.join ((List.range count).map fun i =>
        if controls.testBit i then s!"x q[{i}]; " else "")
      let source := s!"qubit[{count + 1}] q; output bit r; {prepare} " ++
        s!"negctrl({count}) @ x {wires}; r = measure q[{count}];"
      let p ← getOk ((OpenQASM.readIR source) >>= (·.lower))
      let (_, result) ← getOk ((StateVector.machine (fun _ => 0.5)).run p)
      expect (result == [controls != 2^count - 1]) s!"negctrl({count}) on the control state {controls}"
  let source := "const uint N = 2; qubit[N] q; output bit[N] result;
    for uint i in [0:N-1] { rx(pi/3 + 0.1) q[i]; }
    for uint i in [0:N-1] { result[i] = measure q[i]; }"
  let m ← getOk (OpenQASM.readIR source)
  expect (m.program.code.map IR.Call.wires == [[0], [1]]) "static register indices and loop endpoint"
  expect (m.render.contains "gate rx 1/10+pi/3 q1" && m.render.contains "output result bit[2] 0 1")
    "compile-time sizing, exact angles and indexed measurements"
  let roundTrip ← getOk (OpenQASM.readIR (← getOk m.toOpenQASM).render)
  expect (decide (m.program = roundTrip.program)) "round trip after expanding fixed-size loops"
  let exact ← getOk (OpenQASM.readIR "qubit q; rx(0.1) q;")
  let binary ← getOk (OpenQASM.readBinaryIR "qubit q; rx(0.1) q;")
  expect (exact.render.contains "1/10" && binary.render.contains (IR.Angle.render (IR.Angle.closed (IR.dyadic 0.1) 0)))
    "distinct exact and binary64 angle interpretations"
  let gateSource := "include \"stdgates.inc\"; const uint n = 2;
    gate turn(a) t { rx(a/n) t; } qubit q; turn(1) q; turn(1.0) q;"
  let defined ← getOk (OpenQASM.readIR gateSource)
  expect (decide (defined.program.code = List.replicate 2 ⟨.rx, [IR.Angle.closed (1/2) 0], [0]⟩))
    "gate formals are angles and the gate sees preexisting constants"
  let shadow ← getOk (OpenQASM.readIR
    "const uint n = 3; gate turn(n) t { U(n/2,0,0) t; } qubit q; turn(1) q;")
  expect (shadow.render.contains "gate ry 1/2 q0") "gate formals shadow global constants"
  rejects (OpenQASM.readIR
    "gate turn(a) t { U(a/n,0,0) t; } const uint n = 2; qubit q; turn(1) q;")
    "a constant declared after the gate body"
  discard (getOk (OpenQASM.readIR "gate h t { U(pi,0,pi) t; } qubit q; h q;"))
  rejects (OpenQASM.readIR "include \"stdgates.inc\"; gate h t { U(pi,0,pi) t; } qubit q; h q;")
    "a custom gate that shadows an included gate"
  let tiny ← getOk (OpenQASM.readIR "qubit q; rx(5e-324) q; rx(-1.25e-10) q; rx(1.0/7) q;")
  let tinyQASM := (← getOk tiny.toOpenQASM).render
  expect (tinyQASM.contains "rx(5e-324)" && tinyQASM.contains "rx(-125e-12)" &&
    tinyQASM.contains "rx(1.0/7)") "render terminating angles as exact decimal literals"
  expect (decide ((← getOk (OpenQASM.readIR tinyQASM)).program = tiny.program))
    "terminating and nonterminating rational angles round trip exactly"
  rejects (OpenQASM.readIR "qubit q; for int i in [0:0:3] { x q; }") "zero loop step"
  rejects (OpenQASM.readIR "qubit q; for int i in [0:1000000] { x q; }") "oversized static loop"

private def testFixedWidthOpenQASM : IO Unit := do
  for binary in [false, true] do
    for (a, expectedWire) in [(3, 0), (2, 1)] do
      let source := s!"OPENQASM 3.0; include \"stdgates.inc\";
        const uint[2] a = {a}; const uint[2] b = 1; const uint[2] d = 2;
        const uint[2] index = (a+b)/d;
        qubit[3] q; bit result; x q[index]; result = measure q[0];"
      let m ← getOk (if binary then OpenQASM.readBinaryIR source else OpenQASM.readIR source)
      expect (m.program.code.map IR.Call.wires == [[expectedWire]]) "fixed-width gate index"
      let (_, bits) ← getOk ((StateVector.machine (fun _ => 0.5)).run (← getOk m.lower))
      expect (bits == [expectedWire == 0]) "fixed-width index selects the expected output bit"
    let read := if binary then OpenQASM.readBinaryIR else OpenQASM.readIR
    let m ← getOk (read "const uint[2] a = 3; const uint[2] b = 2; const uint[2] z = 0;
      qubit[4] q; x q[(a*b)/b]; x q[(z-b)/b]; x q[(-a)/b];")
    expect (m.program.code.map IR.Call.wires == [[1], [1], [0]])
      "unsigned multiplication, subtraction and negation wrap before division"
    rejects (read "const uint[2] a = 3; const uint[2] b = 1; qubit[4] q; x q[b/(a+b)];")
      "division by a wrapped zero"
    rejects (read "const uint[2] a = 1; const int[2] b = 1; qubit[4] q; x q[a+b];")
      "unsupported signed and unsigned promotion"
    rejects (read "const int[2] a = 1; const int[2] b = 1; qubit[4] q; x q[a+b];")
      "signed integer overflow"

private def testOpenQASMWithoutInclude : IO Unit := do
  let controlled ← getOk (OpenQASM.readIR
    "OPENQASM 3.0; qubit[2] q; output bit x; ctrl @ U(pi,0,pi) q[0],q[1]; x = measure q[1];")
  let qasm := (← getOk controlled.toOpenQASM).render
  expect (!qasm.contains "stdgates.inc" && qasm.contains "output bit x;")
    "a control expansion can be exported with a standard gate name as output"
  let p ← getOk (OpenQASM.readIR qasm)
  expect (decide (p.program.outputRegisters = controlled.program.outputRegisters) &&
    p.program.publicWires == [1]) "preserve the public output declaration and wire"
  let sim := StateVector.machine (fun _ => 0.5)
  for g in Gate.all do
    let args := ["pi/3+1/10", "-pi/5", "2*pi/7", "-pi/11"].take g.parameters
    let words := [g.name] ++ args ++ ["a","b","c"].take g.arity
    let source := "llq 2\nqubit a\nqubit b\nqubit c\ngate " ++ String.intercalate " " words ++
      "\nmeasure b\nreadout\noutput x bit 0\noutput llvqm_x bit[1] 0\n"
    let original ← getOk (fromIR source)
    let exact ← getOk original.toOpenQASM
    let binary ← getOk original.toBinaryOpenQASM
    let reimports ← [OpenQASM.readIR exact.render, OpenQASM.readBinaryIR binary.render].mapM getOk
    let initial := (← getOk original.lower).circuit
    let unmeasured := fun (q : Circuit) => q.code.filter fun i =>
      match i with
      | .op _ => true
      | _ => false
    let apply := fun (basis : Nat) (c : Circuit) => do
      let prepare := ((List.range c.qubits).filter basis.testBit).map fun q => .op (.gate .x [] [q])
      let ready ← (⟨c.qubits, 0, prepare ++ unmeasured c, []⟩ : Circuit).validate
      return (← sim.run ready).1.amplitudes
    for imported in reimports do
      expect (decide (imported.program.outputRegisters = original.program.outputRegisters))
        s!"preserve colliding names and output shapes for {g.name}"
      let actual := (← getOk imported.lower).circuit
      for basis in [:8] do
        let before ← getOk (apply basis initial)
        let after ← getOk (apply basis actual)
        for (a, b) in before.zip after do
          expect ((a.re - b.re).abs < 1e-12 && (a.im - b.im).abs < 1e-12)
            s!"standalone definition of {g.name}, including global phase, on basis state {basis}"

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
  testIRAdapters
  testDynamicIR
  testBinaryOpenQASMElaboration
  testDynamicCLI
  testOptimizerCLI
  testRules
  testCorpusRewrite
  testWideIR
  testQASMRoundTripLimit
  testOpenQASMReadout
  testStaticOpenQASM
  testFixedWidthOpenQASM
  testOpenQASMWithoutInclude
  IO.println "All LLVQM tests passed."
