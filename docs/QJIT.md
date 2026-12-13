# Quantum linking and qJIT

LLVQM links ordered unitary fragments over a shared typed interface. Independently
built Lean libraries can export a `Family signature`, import the linked family,
and link it again. The public API is available with `import LLVQM.QJIT`.

A `Signature` is polymorphic over `T : Sort u`. Its arguments, circuit
interface, and result may depend on both `T` and the qubit count. A client
can use user-defined, dependent, higher-order, abstract, and proof-only types at
their proper universe. `Family.link` requires a common signature, either by
definitional equality or via `Family.transport` with a Lean equality proof.
Wire counts and native representations do not establish type compatibility.
Linked fragments contribute gates. The shared frame defines the ordered wires,
coefficient declarations, and terminal measurement and public readout.

The host maps input into a scoped Lean type descriptor. The example builds
`Fin n → Color` after linking with `n` supplied at runtime. `Request` ties the
payload to both the resolved type and width. `Request.matchPayload` can check
separately received metadata before transporting the typed payload. The
`Response` exposes the request alongside the result so its type witness is
available after execution. A proof-only argument needs no native representation.
The native process receives ordinary QIR and resource counts. Typed values and
decoding stay on the Lean side.

`Family.run` covers results that fit in Lean's `IO` universe. For a higher
result universe, call `Family.prepare` and `Artifact.invoke`, then use
`Prepared.complete` to decode the bits outside `IO`. Resource and gate
capabilities are checked per executable instance. The native host supports
static Base Profile circuits with H, X, Z and CX, terminal Z measurements,
and ordered readout. It admits 1–8 qubits, up to 8 measurement slots,
64 public bits, and 4,096 unitary instructions. The command-line examples
exercise widths 2–8.

## Linux x86_64 binaries

The v0.1.0 archive targets Ubuntu 24.04 x86_64. The standard `llvqm` CLI and
`llvqm-qjit` are in `bin/`, alongside the native host used by `llvqm-qjit`.
qJIT needs the system `libllvm23` runtime with the LLVM 23.1 ABI. Follow the
LLVM APT instructions for Ubuntu Noble and the LLVM 23 repository, then
install `libllvm23`. The archive's `BUILDINFO` records the tested LLVM
package version. The extracted programs run on that system LLVM runtime.
[LLVM APT packages and signing key](https://apt.llvm.org/)

```sh
sha256sum --check llvqm-v0.1.0-linux-x86_64.tar.gz.sha256
tar -xzf llvqm-v0.1.0-linux-x86_64.tar.gz
cd llvqm-v0.1.0-linux-x86_64
# If the system LLVM runtime has not been set up:
# sudo bash install-llvm-23.sh libllvm23
bin/llvqm-qjit color 4
bin/llvqm-qjit switch 4
bin/llvqm-qjit composite 5 --evidence ./qjit-evidence
```

These requests produce `010`, `101`, and `010` using a fixed measurement
sample. The first two have the same width and use different circuits. The
third changes the width and constructs a composite type. Each request creates
a fresh ORC session. The `--evidence` directory stores the checked instance,
an independently assembled concrete reference, the submitted QIR, and the
native compilation and invocation trace.

Use the public Lean API to build and execute custom families. The bundled
command exercises the compiled cases `color`, `switch`, `composite`,
`higher`, and `erased`. See the [example interface](../examples/qjit/QJITExample/Interface.lean)
and [client](../examples/qjit/QJITExample/Main.lean).

## Evidence and boundary

- [The universal composition proofs](../LLVQM/QJIT/Proof.lean)
  compare the complete operator, including phase, with an independent
  product of the two specialized operators. They also cover coefficient
  assumptions, the frame, and ordered outcome weights.
- [The staged build](../ci/test-qjit-link.sh) compiles independent family
  exports, creates the open linked module, and imports its compiled artifact
  into the consumer that links the third component.
- [The Lean regressions](../examples/qjit/QJITExample/Checks.lean)
  check the public interface, type and index mismatches, exact instance
  provenance, corrupted or substituted QIR, and unsupported realizations.
- [The native Linux job](../.github/workflows/quantum-generics.yml) runs the
  original Nat regression and tests the candidate archive in a clean
  environment. It records SHA-256 hashes of the archive and execution evidence.

The Lean proof covers exact LLQ semantics. The concrete LLQ is checker
certified. The handoff checks the actual QIR text and its recovered machine
circuit against the same checked instance. The native host verifies LLVM IR,
the target, resource counts, the static instruction subset, and the calling
convention before adding the module to ORC. Native execution relies on the
QIR adapter, LLVM's parser and compiler, and the small C measurement runtime.
The sample-driven comparison checks the executable path with the independent
LLVQM state-vector reference.
