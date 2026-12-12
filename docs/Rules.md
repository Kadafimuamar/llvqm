# Optimization rule format v1

A rule replaces one contiguous, ordered LLQ gate window. The wire and angle
names in a rule belong to that rule. The same rule can be instantiated in
circuits of different widths and with different angle parameters. The rule
format is JSON with `schema_version` set to `1`.

```json
{
  "schema_version": 1,
  "name": "cancel-full-phase",
  "wires": ["q"],
  "angles": ["a", "b"],
  "requires": ["phase", "cyclotomic"],
  "angle_equalities": [{"lhs": "a+b", "rhs": "2*pi"}],
  "lhs": [
    {"gate": "p", "angles": ["a"], "wires": ["q"]},
    {"gate": "p", "angles": ["b"], "wires": ["q"]}
  ],
  "rhs": []
}
```

Each key in the example is required. Use empty arrays for unused declarations,
conditions, and an empty replacement. An input pattern contains at least one
gate. Unknown keys and schema versions are rejected.

| Field | Meaning |
| --- | --- |
| `name` | Rule identifier using letters, digits, `_`, and `-`. |
| `wires` | Distinct local wire names, each used on the left-hand side. Reuse a name to refer to the same circuit wire. A placement maps different names to different circuit wires. |
| `angles` | Local angle variables. The left-hand side must contain each variable as a bare angle operand at least once so a matcher can bind it. |
| `requires` | LLQ coefficient features `hadamard`, `phase`, `cyclotomic`, and `half`, as needed. Include every feature required by either gate list and any additional feature used in the proof. |
| `angle_equalities` | Exact conditions between affine angle expressions. All must hold under the substitution. |
| `lhs`, `rhs` | Gate lists in execution order. Each object uses the LLQ gate name, exact angle expressions, and ordered wire operands. `gphase` uses an empty wire list. |

Wire and angle names use LLQ identifiers. Angles use the same syntax as LLQ,
with rational radians, formal `pi`, and affine combinations of declared
variables. For example, `-1/3+pi/7` and `2*a+-b` are valid strings. For angle
conditions, like terms are collected over the rationals after substitution.
A binary64 value can be supplied as its exact dyadic fraction. An exact
condition such as `a+b = 2*pi` depends on the formal π term.
[LLQ angles and features](IR.md#gates-and-angles)

## Lean API and proof contract

`import LLVQM.IR.Rules` exposes `Rule`, `Rule.parse`, `Rule.validate`, and
`Rule.Checked.render` without Mathlib. The checker verifies arities, declared
operands, bare angle captures, and the coefficient requirements of the gate
templates. Parsing produces a `Rule.Checked` candidate. `Rule.instantiate`
substitutes exact angles and addresses into the two gate lists.
[Rule implementation](../LLVQM/IR/Rules.lean)

`import LLVQM.IR.RuleProofs` exposes `Rule.Sound` and `Rule.Certified`.
A certificate carries a Lean proof of equality of the full operator, including
global phase, for all valid placements and exact angle substitutions. It
covers every coefficient model supporting the declared features and the
requirements of the instantiated calls. Coefficient requirements introduced
by a substitution must also be available in the host circuit. An application
must preserve the host's coefficient theory and ordered readout. The JSON
example is a candidate. `Rule.certifiedCancelX` is a checked certificate for
the existing adjacent X cancellation law. The CLI uses its standard pass
registry. [Proof interface](../LLVQM/IR/RuleProofs.lean)
