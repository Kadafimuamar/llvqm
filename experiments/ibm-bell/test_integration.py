"""Local regressions for the Lean CLI, LLVM, Qiskit and Bell certificates."""

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import numpy as np
from qiskit import qasm3
from qiskit.quantum_info import Operator
from qiskit.transpiler import generate_preset_pass_manager
from qiskit_aer import AerSimulator
from qiskit_ibm_runtime.fake_provider import FakeTorino

import run

CLI = run.ROOT / ".lake/build/bin/llvqm"
HEADER = 'OPENQASM 3.0; include "stdgates.inc"; '


def convert(source, mode="to-qasm"):
    ir = subprocess.check_output([CLI, "to-qir", "-"], input=source.encode())
    if shutil.which("llvm-as") and shutil.which("llvm-dis"):
        bitcode = subprocess.check_output(["llvm-as"], input=ir)
        ir = subprocess.check_output(["llvm-dis"], input=bitcode)
    return subprocess.check_output([CLI, mode, "-"], input=ir).decode()


def export_ir(body):
    source = "llq 1\nqubit q\n" + body + "\n"
    data = subprocess.check_output([CLI, "to-qiskit", "--from", "ir", "-"], input=source.encode())
    return qasm3.loads(json.loads(data)["qasm"])


def check_matrix(circuit, expected):
    np.testing.assert_allclose(Operator(circuit).data, expected, rtol=0, atol=1e-12, equal_nan=False)


def u3_matrix(theta, phi, lam):
    c, s = np.cos(theta / 2), np.sin(theta / 2)
    return np.exp(-0.5j * (theta + phi + lam)) * np.array([
        [c, -np.exp(1j * lam) * s],
        [np.exp(1j * phi) * s, np.exp(1j * (phi + lam)) * c],
    ])


class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = run.verified_sources()

    def test_llvqm_ir_bell(self):
        bell = run.ROOT / "examples/bell.llq"
        ir = subprocess.check_output([CLI, "to-ir", bell])
        self.assertIn(b"axiom 0 h star = h", ir)
        qir = subprocess.check_output([CLI, "to-qir", "--from", "ir", "-"], input=ir)
        if shutil.which("llvm-as") and shutil.which("llvm-dis"):
            qir = subprocess.check_output(["llvm-dis"], input=subprocess.check_output(["llvm-as"], input=qir))
        imported = subprocess.check_output([CLI, "to-ir", "--from", "qir", "-"], input=qir)
        self.assertEqual(imported, subprocess.check_output([CLI, "to-ir", run.ROOT / "examples/bell.qasm"]))
        qasm = subprocess.check_output([CLI, "to-qasm", "--from", "ir", "-"], input=imported)
        exported = json.loads(subprocess.check_output([CLI, "to-qiskit", bell]))
        self.assertEqual(exported["qasm"], qasm.decode())
        self.assertEqual(exported["outputs"], [0, 1])
        circuit = qasm3.loads(exported["qasm"])
        expected = qasm3.loads(self.sources["zz"].decode())
        check_matrix(circuit.remove_final_measurements(inplace=False),
                     Operator(expected.remove_final_measurements(inplace=False)).data)
        counts = AerSimulator().run(circuit, shots=128, seed_simulator=42).result().get_counts()
        self.assertEqual(set(counts), {"00", "11"})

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

    def test_u3_global_phase(self):
        check_matrix(export_ir("gate u3 pi 0 0 q"), [[0, 1j], [-1j, 0]])
        expected = u3_matrix(np.pi / 3, -np.pi / 5, np.pi / 7)
        check_matrix(export_ir("gate u3 pi/3 -pi/5 pi/7 q"), expected)
        # The QIR path must preserve each branch's own phase.
        source = HEADER + ("qubit q; bit b=measure q; if (b) u3(pi/3,-pi/5,pi/7) q; "
                           "else u3(0,pi,0) q;")
        circuit = qasm3.loads(json.loads(convert(source, "to-qiskit"))["qasm"])
        self.assertEqual(circuit.global_phase, 0)
        yes, no = circuit.data[-1].operation.blocks
        check_matrix(yes, expected)
        check_matrix(no, u3_matrix(0, np.pi, 0))

    def test_constant_expressions(self):
        for expr in ["(1/2)*2*pi", "(3/2)*pi", "5.0/2", "1/2e0*pi", "-5/2", "5/(-2)",
                     "1 + 2*3 - 5/2", "(9007199254740993-9007199254740992)*pi"]:
            with self.subTest(expr=expr):
                source = HEADER + f"qubit q; rx({expr}) q;"
                before = qasm3.loads(source)
                after = qasm3.loads(convert(source))
                self.assertEqual(before.data[0].operation.params, after.data[0].operation.params)
                check_matrix(after, Operator(before).data)

    def test_feedback(self):
        source = (run.ROOT / "examples/feedback.qasm").read_text()
        circuit = qasm3.loads(convert(source))
        self.assertEqual(circuit.count_ops()["if_else"], 1)
        for polarity in ["b", "!b"]:
            source = HEADER + f"qubit q; bit b; x q; b=measure q; if ({polarity}) x q; b=measure q;"
            circuit = qasm3.loads(convert(source))
            counts = AerSimulator().run(circuit, shots=16).result().get_counts()
            self.assertEqual(counts, {"0" if polarity == "b" else "1": 16})

    def test_sparse_readout(self):
        source = HEADER + "qubit q; bit tmp; output bit result; x q; result=measure q;"
        circuit = qasm3.loads(convert(source))
        self.assertEqual(circuit.num_clbits, 1)
        self.assertEqual(AerSimulator().run(circuit, shots=16).result().get_counts(), {"1": 16})

    def test_external_projection(self):
        source = HEADER + """qubit[3] q; bit[7] b; output bit[3] out;
            x q[0]; b[5]=measure q[0]; b[2]=measure q[1]; measure q[2];
            out[0]=b[5]; out[1]=b[2]; out[2]=b[5];"""
        exported = json.loads(convert(source, "to-qiskit"))
        circuit = qasm3.loads(exported["qasm"])
        counts = AerSimulator().run(circuit, shots=16).result().get_counts()
        self.assertEqual(exported["outputs"], [1, 0, 1])
        self.assertEqual(len(counts), 1)
        # A Qiskit key prints the highest-indexed classical bit first.
        key = next(iter(counts))
        self.assertEqual("".join(key[-1-i] for i in exported["outputs"]), "101")
        discarded = json.loads(convert(HEADER + "qubit q; measure q;", "to-qiskit"))
        self.assertEqual(discarded["outputs"], [])
        self.assertEqual(qasm3.loads(discarded["qasm"]).num_clbits, 1)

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

    def test_certificate_rejects_sorry_even_without_fatal_warnings(self):
        with tempfile.TemporaryDirectory() as temp:
            for name, data in self.sources.items():
                (Path(temp) / f"{name}.qasm").write_bytes(data)
            source = (run.HERE / "Verify.lean").read_text()
            proof = "⟨xProgram, by rfl, by cbv, by rfl, x_probability⟩"
            self.assertIn(proof, source)
            test_file = Path(temp) / "Verify.lean"
            test_file.write_text(source.replace(proof, "by sorry"))
            result = subprocess.run(["lake", "env", "lean", test_file], cwd=run.ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unapproved axioms [sorryAx]", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
