"""Check the Shor benchmark and scheduled outputs against the analytic phase distribution."""

import argparse
import hashlib
import io
import json
import os
import subprocess
import sys
from fractions import Fraction
from importlib.metadata import version
from math import gcd
from pathlib import Path

# Avoid the Aer OpenMP fork handler when starting the QPY bridge on macOS.
if sys.platform == "darwin":
    os.environ.setdefault("KMP_INIT_AT_FORK", "FALSE")

import numpy as np
from qiskit import qpy
from qiskit_aer import AerSimulator

from llvqm_rl.benchmarks import evaluation_benchmarks
from llvqm_rl.client import LLVQMClient


TOLERANCE = 1e-10
ORDER = 6


def phase_distribution(cli, simulator, source, outputs):
    qpy_data = subprocess.check_output(
        [cli, "to-qiskit", "-"], input=source.encode(), timeout=30,
        env={**os.environ, "LLVQM_PYTHON": sys.executable},
    )
    circuit, = qpy.load(io.BytesIO(qpy_data))
    readout = tuple(circuit.find_bit(instruction.qubits[0]).index
                    for instruction in circuit.data if instruction.operation.name == "measure")
    if readout != outputs:
        raise ValueError(f"The QPY readout order changed from {outputs} to {readout}")
    unitary = circuit.remove_final_measurements(inplace=False)
    unitary.save_probabilities(list(outputs), label="phase")
    return simulator.run(unitary, shots=1).result().data(0)["phase"]


def check(report, client):
    simulator = AerSimulator(method="statevector", max_parallel_threads=1)
    validations = {}
    for case in evaluation_benchmarks(report["configuration"]["evaluation_seed"]):
        if not case.name.startswith("shor-21-"):
            continue
        row = report["evaluation"][case.name]
        if hashlib.sha256(case.llq.encode()).hexdigest() != row["sha256"]:
            raise ValueError(f"The generated input changed for {case.name}")

        # The residue register labels the exponent classes modulo six. Its
        # orthogonal states contribute independent Fourier probabilities.
        size = 1 << len(case.outputs)
        indices = np.arange(size)
        expected = sum(abs(np.fft.fft((indices % ORDER == residue).astype(float))) ** 2
                       for residue in range(ORDER)) / size**2

        schedules = {"input": (), "oracle": tuple(row["oracle"]["passes"])}
        schedules.update({key: tuple(run["passes"]) for key, run in row["runs"].items()
                          if key.startswith("learned-")})
        measured = {}
        for schedule in dict.fromkeys(schedules.values()):
            source = client.optimize(case.llq, schedule).llq if schedule else case.llq
            probabilities = phase_distribution(client.executable, simulator, source, case.outputs)
            np.testing.assert_allclose(probabilities, expected, rtol=0, atol=TOLERANCE,
                                       equal_nan=False, err_msg=f"{case.name} {schedule}")
            peaks = sorted(map(int, np.argsort(probabilities)[-ORDER:]))
            candidates = {Fraction(peak, size).limit_denominator(21).denominator for peak in peaks}
            order = min(candidate for candidate in candidates if pow(2, candidate, 21) == 1)
            factors = sorted(gcd(pow(2, order // 2, 21) + sign, 21) for sign in (-1, 1))
            if order != ORDER or factors != [3, 7]:
                raise ValueError(f"Unexpected order and factors for {case.name} {schedule}")
            measured[schedule] = {"passes": schedule, "phase_peaks": peaks, "order": order,
                                  "factors": factors, "max_error": float(max(abs(probabilities - expected)))}
        validations[case.name] = [dict(measured[schedule], policies=[key for key, value in schedules.items()
                                                                   if value == schedule])
                                  for schedule in measured]
    return {"qiskit": version("qiskit"), "aer": version("qiskit-aer"),
            "tolerance": TOLERANCE, "cases": validations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    report = json.loads(args.report.read_text(encoding="utf-8"))
    print(json.dumps(check(report, LLVQMClient()), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
