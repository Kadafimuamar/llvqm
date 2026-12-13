"""Local regressions for the Lean CLI, LLVM, Qiskit and Bell certificates."""

import io
import os
import runpy
import shutil
import subprocess
import tempfile
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

# On macOS, Aer can register an OpenMP fork handler that opens shared memory
# before subprocess execs the Lean CLI. All subprocesses exec a fresh program.
if sys.platform == "darwin":
    os.environ.setdefault("KMP_INIT_AT_FORK", "FALSE")

import numpy as np
from openqasm3 import ast, parse
from qiskit import QuantumCircuit, qasm3, qpy
from qiskit.circuit import Parameter
from qiskit.circuit.library import CXGate, GlobalPhaseGate, U3Gate
from qiskit.quantum_info import Operator, Statevector
from qiskit.transpiler import generate_preset_pass_manager
from qiskit_aer import AerSimulator
from qiskit_ibm_runtime.fake_provider import FakeTorino

import run

CLI = run.CLI
HEADER = 'OPENQASM 3.0; include "stdgates.inc"; '


def load_qpy(data):
    return qpy.load(io.BytesIO(data))[0]


def dump_qpy(circuit):
    out = io.BytesIO()
    qpy.dump(circuit, out)
    return out.getvalue()


def llvm_round_trip(qir):
    if shutil.which("llvm-as") and shutil.which("llvm-dis"):
        return subprocess.check_output(["llvm-dis"], input=subprocess.check_output(["llvm-as"], input=qir))
    return qir


def export_ir(body):
    source = "llq 1\nqubit q\n" + body + "\n"
    return load_qpy(run.convert("to-qiskit", source=source.encode()))


def check_matrix(circuit, expected):
    np.testing.assert_allclose(Operator(circuit).data, expected, rtol=0, atol=1e-12, equal_nan=False)


def u_matrix(theta, phi, lam):
    c, s = np.cos(theta / 2), np.sin(theta / 2)
    return np.array([
        [c, -np.exp(1j * lam) * s],
        [np.exp(1j * phi) * s, np.exp(1j * (phi + lam)) * c],
    ])


class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = run.check_source_round_trips(run.read_sources())

    def test_all_transpiler_directions(self):
        sources = {
            "qir": llvm_round_trip((run.ROOT / "examples/bell.ll").read_bytes()),
            "qasm": self.sources["zz"],
            "qiskit": dump_qpy(qasm3.loads(self.sources["zz"].decode())),
        }
        expected_ir = run.convert("to-ir", "--from", "qasm", source=sources["qasm"])
        expected_qir = run.convert("to-qir", source=expected_ir)
        bell = run.ROOT / "examples/bell.llq"
        self.assertIn(b"axiom 0 h star = h", subprocess.check_output([CLI, "to-ir", bell]))
        for source_format, source in sources.items():
            with self.subTest(source=source_format):
                self.assertEqual(run.convert("to-qir", "--from", source_format, source=source), expected_qir)
                for target in sources:
                    # Compare the one-command route with the corresponding
                    # explicit LLQ pipeline, comparing the shared circuit in QIR.
                    emitted = run.convert(f"to-{target}", "--from", source_format, source=source)
                    via_ir = run.convert(f"to-{target}", source=expected_ir)
                    for data in (emitted, via_ir):
                        self.assertEqual(run.convert("to-qir", "--from", target, source=data), expected_qir)

        circuit = load_qpy(run.convert("to-qiskit", source=bell.read_bytes()))
        expected = qasm3.loads(sources["qasm"].decode())
        check_matrix(circuit.remove_final_measurements(inplace=False),
                     Operator(expected.remove_final_measurements(inplace=False)).data)
        simulator = AerSimulator(max_parallel_threads=1)
        counts = simulator.run(circuit, shots=128, seed_simulator=42).result().get_counts()
        self.assertEqual(set(counts), {"00", "11"})

        with tempfile.TemporaryDirectory() as temp:
            (Path(temp) / "qiskit.py").write_text('raise ImportError("unexpected local import")\n')
            qpy_path = Path(temp) / "bell.qpy"
            env = {**os.environ, "LLVQM_PYTHON": sys.executable, "PYTHONPATH": temp}
            subprocess.run([CLI, "to-qiskit", bell, "-o", qpy_path], cwd=temp, env=env, check=True)
            self.assertEqual(subprocess.check_output([CLI, "to-qir", qpy_path], cwd=temp, env=env), expected_qir)

    def test_ir_parameters(self):
        src = run.ROOT / "examples/rotations.llq"
        result = subprocess.run([CLI, "to-qasm", src], capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"unbound angle", result.stderr)
        qasm = subprocess.check_output([CLI, "to-qasm", "--bind", "theta=pi/2", src])
        circuit = qasm3.loads(qasm.decode()).remove_final_measurements(inplace=False)
        expected = qasm3.loads(HEADER + "qubit q; rz(3*pi/4) q;")
        check_matrix(circuit, Operator(expected).data)

    def test_exact_periods(self):
        base = 2**54
        check_matrix(export_ir(f"gate rx {base}*pi q"), np.eye(2))
        check_matrix(export_ir(f"gate rx {base + 1}*pi q"), [[0, -1j], [-1j, 0]])
        check_matrix(export_ir(f"gate rz {base + 2}*pi q"), -np.eye(2))
        check_matrix(export_ir(f"qubit t\ngate crz -{base + 2}*pi q t"), np.diag([1, -1, 1, -1]))
        check_matrix(export_ir(f"gate U {base + 2}*pi 0 0 q"), -np.eye(2))
        check_matrix(export_ir(f"gate u3 0 {base + 2}*pi 0 q"), -np.eye(2))
        check_matrix(export_ir(f"gate u3 {base + 2}*pi 0 0 q"), np.eye(2))

    def test_large_merged_rz_preserves_matrix(self):
        huge = int(1e308)
        for left, right in [(2**53, 1), (-(2**53), -1), (huge, huge)]:
            with self.subTest(left=left, right=right):
                before = export_ir(f"gate h q\ngate rz {left} q\ngate rz {right} q\ngate h q")
                after = export_ir(f"gate h q\ngate rz {left}+{right} q\ngate h q")
                check_matrix(after, Operator(before).data)

    def test_large_angles_preserve_observable_phase(self):
        base = 2**54
        for gate, operands in [("p", "q"), ("crz", "c q")]:
            controlled = gate == "crz"
            for suffix, shift in [("", 0), ("+pi/2", np.pi / 2), ("+2*pi", 2 * np.pi)]:
                with self.subTest(gate=gate, shift=suffix):
                    declarations = "qubit q\nqubit c\n" if controlled else "qubit q\n"
                    controls = "gate h c\n" if controlled else ""
                    source = (f"llq 1\n{declarations}{controls}gate h q\n"
                              f"gate {gate} {base}{suffix} {operands}\ngate h q\n").encode()
                    qir = run.convert("to-qir", source=source)
                    actual = load_qpy(run.convert("to-qiskit", "--from", "qir", source=qir))
                    expected = QuantumCircuit(2 if controlled else 1)
                    if controlled:
                        expected.h(1)
                    apply, wires = (expected.crz, (1, 0)) if controlled else (expected.p, (0,))
                    expected.h(0)
                    # Compute the reference as two gates so binary64 addition
                    # never discards the shift before the trig functions run.
                    apply(base, *wires)
                    apply(shift, *wires)
                    expected.h(0)
                    check_matrix(actual, Operator(expected).data)
                    if not suffix:
                        np.testing.assert_array_equal(
                            actual.data[-2].operation.params, [float(base)])

    def test_u3_global_phase(self):
        check_matrix(export_ir("gate u3 pi 0 0 q"), [[0, 1j], [-1j, 0]])
        theta, phi, lam = np.pi / 3, -np.pi / 5, np.pi / 7
        expected = np.exp(-0.5j * (theta + phi + lam)) * u_matrix(theta, phi, lam)
        check_matrix(export_ir("gate u3 pi/3 -pi/5 pi/7 q"), expected)
        llq = b"llq 1\nqubit q\ngate u3 pi/3 -pi/5 pi/7 q\n"
        qasm = run.convert("to-qasm", source=llq)
        check_matrix(qasm3.loads(qasm.decode()), expected)

    def test_openqasm_u_global_phase(self):
        theta, phi, lam = np.pi / 3, -np.pi / 5, np.pi / 7
        for gate, expected in (
            ("U(2*pi,0,0)", np.eye(2)),
            ("U(pi/3,-pi/5,pi/7)", np.exp(0.5j * theta) * u_matrix(theta, phi, lam)),
            ("u3(pi/3,-pi/5,pi/7)", np.exp(-0.5j * (phi + lam)) * u_matrix(theta, phi, lam)),
            ("u2(-pi/5,pi/7)", np.exp(-0.5j * (phi + lam)) * u_matrix(np.pi / 2, phi, lam)),
        ):
            with self.subTest(gate=gate):
                qasm = (HEADER + f"qubit q; {gate} q;").encode()
                qir = run.convert("to-qir", "--from", "qasm", source=qasm)
                qpy_data = run.convert("to-qiskit", "--from", "qir", source=qir)
                check_matrix(load_qpy(qpy_data), expected)
        llq = b"llq 1\nqubit q\ngate U 2*pi 0 0 q\n"
        qasm = run.convert("to-qasm", source=llq)
        check_matrix(qasm3.loads(qasm.decode()), -np.eye(2))
        source = (HEADER + "qubit[2] q; CX q[0], q[1];").encode()
        controlled = QuantumCircuit(2)
        controlled.p(np.pi / 2, 0)
        controlled.cx(0, 1)
        for opts in ((), ("--binary64-qasm",)):
            emitted = run.convert("to-qasm", "--from", "qasm", *opts, source=source)
            check_matrix(qasm3.loads(emitted.decode()), Operator(controlled).data)

    def test_qpy_requires_patched_qiskit(self):
        bridge = run.ROOT / "LLVQM" / "Qiskit" / "bridge.py"
        for installed in ("2.6.1", "2.6.2", "2.6.3rc1"):
            with self.subTest(installed=installed), patch("importlib.metadata.version", return_value=installed):
                main = runpy.run_path(bridge)["main"]
                with patch.object(sys, "argv", ["bridge.py", "read"]), patch.object(qpy, "load") as load:
                    with self.assertRaisesRegex(ValueError, r"stable Qiskit release 2\.6\.3 or later"):
                        main()
                    load.assert_not_called()

    def test_native_qiskit_input(self):
        circuit = QuantumCircuit(3, global_phase=0.125)
        circuit.append(U3Gate(0.25, -0.5, 0.75), [0])
        circuit.crx(0.25, 0, 2)
        circuit.cu(0.4, -0.3, 0.2, -0.1, 2, 1)
        circuit.append(GlobalPhaseGate(-0.0625), [])
        circuit.rz(0.0, 1)
        expected = Operator(circuit).data
        serialized = dump_qpy(circuit)
        llq = run.convert("to-ir", "--from", "qiskit", source=serialized)
        self.assertIn(b"gate gphase 1/8", llq)
        self.assertIn(b"gate U 1/4 -1/2 3/4 q0", llq)
        check_matrix(load_qpy(run.convert("to-qiskit", source=llq)), expected)
        qasm = run.convert("to-qasm", "--from", "qiskit", source=serialized)
        check_matrix(qasm3.loads(qasm.decode()), expected)

    def test_qpy_repeated_terminal_measurements(self):
        circuit = QuantumCircuit(1, 2)
        circuit.h(0)
        circuit.measure(0, 0)
        circuit.measure(0, 1)
        llq = run.convert("to-ir", "--from", "qiskit", source=dump_qpy(circuit))
        self.assertTrue(llq.startswith(b"llq 2\n"), llq)
        unitary, readout = llq.split(b"measure ", maxsplit=1)
        self.assertEqual(readout.splitlines(), [b"q0", b"readout", b"output out bit[2] 0 0"])
        prepared = load_qpy(run.convert("to-qiskit", source=unitary))
        slots = [int(slot) for slot in readout.splitlines()[-1].split()[3:]]
        probabilities = {
            "".join(outcome[slot] for slot in slots): probability
            for outcome, probability in Statevector.from_instruction(prepared).probabilities_dict().items()
        }
        self.assertEqual(set(probabilities), {"00", "11"})
        np.testing.assert_allclose(list(probabilities.values()), [0.5, 0.5])

        circuit = QuantumCircuit(2, 3)
        circuit.measure(0, 2)
        circuit.measure(0, 1)
        circuit.measure(1, 0)
        ordered = run.convert("to-ir", "--from", "qiskit", source=dump_qpy(circuit))
        self.assertTrue(ordered.endswith(b"measure q1\nmeasure q0\nreadout\noutput out bit[3] 0 1 1\n"),
                        ordered)
        circuit.measure(1, 0)
        self.assert_rejected("ir", "qiskit", dump_qpy(circuit), b"requires distinct measurement slots")

    def test_constant_expressions(self):
        for expr in ["(1/2)*2*pi", "(3/2)*pi", "5.0/2", "1/2e0*pi", "-5/2", "5/(-2)",
                     "1 + 2*3 - 5/2", "(9007199254740993-9007199254740992)*pi"]:
            with self.subTest(expr=expr):
                source = HEADER + f"qubit q; rx({expr}) q;"
                before = qasm3.loads(source)
                qir = llvm_round_trip(run.convert("to-qir", "--from", "qasm", "--binary64-qasm",
                                                  source=source.encode()))
                qasm = run.convert("to-qasm", "--from", "qir", "--binary64-qasm", source=qir)
                after = qasm3.loads(qasm.decode())
                self.assertEqual(before.data[0].operation.params, after.data[0].operation.params)
                check_matrix(after, Operator(before).data)

    def assert_rejected(self, target, source_format, source, diagnostic):
        result = subprocess.run([CLI, f"to-{target}", "--from", source_format, "-"], input=source,
                                env={**os.environ, "LLVQM_PYTHON": sys.executable}, capture_output=True)
        self.assertEqual(result.returncode, 1, result)
        self.assertEqual(result.stdout, b"")
        self.assertIn(diagnostic, result.stderr)

    def test_dynamic_round_trips(self):
        feedback = (run.ROOT / "examples/feedback.qasm").read_bytes()
        llq = run.convert("to-ir", "--from", "qasm", source=feedback)
        self.assertTrue(llq.startswith(b"llq 3\n"))
        qasm = run.convert("to-qasm", source=llq)
        statements = parse(qasm.decode()).statements
        self.assertTrue(any(isinstance(stmt, ast.BranchingStatement) for stmt in statements))
        self.assertEqual(run.convert("to-ir", "--from", "qasm", source=qasm), llq)
        qir = llvm_round_trip(run.convert("to-qir", source=llq))
        self.assertIn(b'"adaptive_profile"', qir)
        from_qir = run.convert("to-ir", "--from", "qir", source=qir)
        self.assertTrue(from_qir.startswith(b"llq 3\n"))
        self.assertIn(b"\nreset q0\n", from_qir)
        self.assertIn(b"\noutput out bit[3] 0 1 2\n", from_qir)
        for statement, symbol in [("reset q;", b"reset__body"), ("barrier q;", b"barrier_1__body")]:
            source = (HEADER + f"qubit q; {statement}").encode()
            self.assertIn(symbol, run.convert("to-qir", "--from", "qasm", source=source))

    def test_unrepresentable_inputs(self):
        feedback = (run.ROOT / "examples/feedback.qasm").read_bytes()
        self.assert_rejected("qiskit", "qasm", feedback, b"QPY output does not support llq 3")
        nested = HEADER + "qubit q; bit b = measure q; if (b) { if (b) x q; }"
        self.assert_rejected("ir", "qasm", nested.encode(), b"inside a branch")
        for statement in ("", "x q; b[1]=measure q;"):
            source = (HEADER + f"qubit q; bit[2] b; {statement}").encode()
            self.assert_rejected("qiskit", "qasm", source, b"measurement for every implicit OpenQASM output bit")

        circuit = QuantumCircuit(2, 1)
        circuit.measure(0, 0)
        circuit.x(1)
        self.assert_rejected("qasm", "qiskit", dump_qpy(circuit), b"requires terminal measurements")
        circuit = QuantumCircuit(2)
        circuit.append(CXGate(ctrl_state=0), [0, 1])
        self.assert_rejected("qir", "qiskit", dump_qpy(circuit), b"open controls")
        circuit = QuantumCircuit(1)
        circuit.rx(Parameter("theta"), 0)
        self.assert_rejected("ir", "qiskit", dump_qpy(circuit), b"bind all Qiskit")
        self.assert_rejected("qasm", "qiskit", dump_qpy([circuit, circuit]), b"exactly one QuantumCircuit")
        self.assert_rejected("ir", "qiskit", b"invalid QPY", b"Qiskit:")

    def test_readout_order(self):
        source = HEADER + """qubit[2] q; bit[7] tmp; output bit[2] result;
            x q[1]; result[1]=measure q[0]; result[0]=measure q[1];"""
        serialized = run.convert("to-qiskit", "--from", "qasm", source=source.encode())
        circuit = load_qpy(serialized)
        self.assertEqual(circuit.num_clbits, 2)
        simulator = AerSimulator(max_parallel_threads=1)
        self.assertEqual(simulator.run(circuit, shots=16).result().get_counts(), {"01": 16})
        reversed_measurements = QuantumCircuit(2, 2)
        reversed_measurements.x(1)
        reversed_measurements.measure(0, 1)
        reversed_measurements.measure(1, 0)
        ir = run.convert("to-ir", "--from", "qiskit", source=dump_qpy(reversed_measurements))
        self.assertTrue(ir.endswith(b"measure q1\nmeasure q0\n"), ir)
        self.assertEqual(run.convert("to-ir", "--from", "qiskit", source=serialized), ir)
        implicit = HEADER + "qubit[2] q; bit[2] result; x q[1]; result[0]=measure q[1]; result[1]=measure q[0];"
        self.assertEqual(run.convert("to-qir", "--from", "qasm", source=implicit.encode()),
                         run.convert("to-qir", source=ir))

    def test_exact_static_gate_expansion(self):
        source = (HEADER + """qubit[3] q;
            gate turn(a) t { gphase(a/2); rx(a) t; }
            gate nested(a) c,t { ctrl @ turn(a) c,t; }
            h q[0]; nested(pi/3) q[0],q[1];
            negctrl @ inv @ rx(pi/7) q[2],q[0];
            ctrl(2) @ p(pi/11) q[0],q[1],q[2];
            for int i in [0:2] { pow(2) @ rz(pi/5) q[i]; }
            """).encode()
        expected = QuantumCircuit(3)
        expected.h(0)
        expected.p(np.pi / 6, 0)
        expected.crx(np.pi / 3, 0, 1)
        expected.x(2)
        expected.crx(-np.pi / 7, 2, 0)
        expected.x(2)
        expected.mcp(np.pi / 11, [0, 1], 2)
        for wire in range(3):
            expected.rz(2 * np.pi / 5, wire)
        llq = run.convert("to-ir", "--from", "qasm", source=source)
        output = run.convert("to-qasm", source=llq)
        parse(output.decode())
        check_matrix(qasm3.loads(output.decode()), Operator(expected).data)

    def test_multi_control_negctrl_complements_the_all_ones_condition(self):
        source = (HEADER + """qubit[3] q;
            gate turn(a) t { h t; rz(a) t; gphase(a/2); }
            negctrl(2) @ turn(pi/3) q[0],q[1],q[2];
            """).encode()
        target = QuantumCircuit(1, global_phase=np.pi / 6)
        target.h(0)
        target.rz(np.pi / 3, 0)
        expected = np.eye(8, dtype=complex)
        for controls in (0, 1, 2):
            block = np.ix_([controls, controls + 4], [controls, controls + 4])
            expected[block] = Operator(target).data
        data = run.convert("to-qiskit", "--from", "qasm", source=source)
        check_matrix(load_qpy(data), expected)

    def test_exact_round_trip_preserves_named_measurements(self):
        source = HEADER + """qubit[2] wires; bit raw;
            output bit q; output bit[1] mirror;
            h wires[0]; h wires[1];
            raw = measure wires[0]; measure wires[1];
            mirror[0] = raw; q = raw;
            """
        with tempfile.TemporaryDirectory() as temp:
            input_path = Path(temp) / "input.qasm"
            ir = Path(temp) / "circuit.llq"
            output = Path(temp) / "roundtrip.qasm"
            reimport = Path(temp) / "reimport.llq"
            input_path.write_text(source)
            for args in (["to-ir", input_path, "-o", ir], ["verify", ir], ["to-qasm", ir, "-o", output],
                         ["to-ir", output, "-o", reimport], ["verify", reimport]):
                subprocess.run([CLI, *args], check=True, timeout=20)
            self.assertEqual(ir.read_text(), reimport.read_text())
            statements = parse(output.read_text()).statements
            registers = [s for s in statements if isinstance(s, ast.IODeclaration)]
            self.assertEqual([(r.identifier.name, r.type.size.value if r.type.size else None) for r in registers],
                             [("q", None), ("mirror", 1)])
            measurements = [s for s in statements if isinstance(s, ast.QuantumMeasurementStatement)]
            self.assertEqual([m.target is None for m in measurements], [False, True])
            aliases = [s for s in statements if isinstance(s, ast.ClassicalAssignment)]
            self.assertEqual(len(aliases), 2)
            self.assertEqual(aliases[0].rvalue, aliases[1].rvalue)

    def test_torino_snapshot(self):
        backend = FakeTorino()
        pair = (92, 99)
        pm = generate_preset_pass_manager(
            backend=backend, initial_layout=list(pair), optimization_level=1,
            seed_transpiler=run.TRANSPILE_SEED,
        )
        simulator = AerSimulator.from_backend(backend, method="density_matrix", max_parallel_threads=1)
        self.assertFalse(simulator.options.noise_model.is_ideal())
        shots = 512
        for basis, source in self.sources.items():
            with self.subTest(basis=basis):
                ir = run.convert("to-ir", "--from", "qasm", source=source)
                gates, marker, readout = ir.partition(b"measure q0\n")
                self.assertEqual(marker, b"measure q0\n")
                with_pair = gates + b"gate x q0\ngate x q0\n" + marker + readout
                optimized = run.convert("opt", "--passes=cancel-x", "--verify-each", source=with_pair)
                self.assertEqual(optimized, ir)
                compiled = pm.run(load_qpy(run.convert("to-qiskit", source=optimized)))
                reference = qasm3.loads(source.decode()).remove_final_measurements(inplace=False)
                run.validate_isa(compiled, backend.target, pair, Operator(reference))
                counts = simulator.run(compiled, shots=shots, seed_simulator=532).result().get_counts()
                self.assertEqual(sum(counts.values()), shots)
                self.assertFalse(set(counts) - set(run.EXPECTED))
                self.assertGreater((counts.get("00", 0) + counts.get("11", 0)) / shots, 0.9)

    def test_missing_x_basis_change(self):
        backend = FakeTorino()
        xx = qasm3.loads(self.sources["xx"].decode())
        zz = qasm3.loads(self.sources["zz"].decode())
        reference = Operator(xx.remove_final_measurements(inplace=False))
        for pair in [(0, 1), (92, 99)]:
            pm = generate_preset_pass_manager(
                backend=backend, initial_layout=list(pair), optimization_level=1,
                seed_transpiler=run.TRANSPILE_SEED,
            )
            compiled = pm.run(xx)
            run.validate_isa(compiled, backend.target, pair, reference)
            compiled.global_phase += np.pi
            with self.assertRaisesRegex(ValueError, "operator differs"):
                run.validate_isa(compiled, backend.target, pair, reference)
            with self.assertRaisesRegex(ValueError, "operator differs"):
                run.validate_isa(pm.run(zz), backend.target, pair, reference)


class Certificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = run.verified_sources()

    def test_certificate_rejects_sorry_even_without_fatal_warnings(self):
        with tempfile.TemporaryDirectory() as temp:
            for name, data in self.sources.items():
                (Path(temp) / f"{name}.qasm").write_bytes(data)
            source = (run.HERE / "Verify.lean").read_text()
            proof = "x_probability⟩"
            self.assertIn(proof, source)
            test_file = Path(temp) / "Verify.lean"
            test_file.write_text(source.replace(proof, "by sorry⟩"))
            result = subprocess.run(["lake", "env", "lean", test_file], cwd=run.ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unapproved axioms [sorryAx]", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
