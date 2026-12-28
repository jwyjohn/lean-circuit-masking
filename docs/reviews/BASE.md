# Base library corrections

## Goal

Apply the documentation findings of [X1](X1.md) and [X2](X2.md) to the base library.
Check every imported constant defined by a `Masking` module in the axiom audit.
Keep the names, statements, definitions and proofs of the library unchanged.

## Applied corrections

Lean paths in the table start under `Masking/` unless they name `Audit.lean`.
The numbered notes are in [docs/research](../research/README.md).
The research notes mark corrections with “Corrected:” and retain the source labels.

| Finding | File | What changed |
| --- | --- | --- |
| X1 Wrong 1 | `Audit.lean`, `README.md` | Select all imported constants by defining module. Document transitive dependencies, scope, totals and both listing options. |
| X1 Wrong 2 | `Circuit/Builder.lean`, `Circuit/Masked.lean`, `README.md` | Describe the caller's base, the allocation counter, invalid arguments and final output checks. A valid counter does not certify random port use. |
| X1 Wrong 3 | `Circuit/Basis.lean`, `Complexity/Measures.lean`, `Gadgets/Goubin.lean` | The counts use fixed lists of symbols. Both subtractions count at every width, including one bit where subtraction equals XOR. |
| X1 Wrong 4 | `Gadgets/HighOrderB2A.lean`, note 02 §6 | State weak inequalities from two shares for randomness and three for operations. At two shares the random counts agree. |
| X1 Wrong 5 | `Gadgets/Goubin.lean`, notes 02, 04 and 05 | Give the natural subtraction formula for A2B. The count is ten at zero width and `5 * k + 5` at positive widths. |
| X1 Wrong 6 | `README.md`, `Gadgets/{Linear,Goubin,Mult,HighOrderB2A}.lean`, notes 01, 02, 03 and 05 | State share counts, widths and orders for the concrete results. Include the positive share hypothesis for BCZ correctness and SNI. |
| X1 Wrong 7 | `README.md`, note 02 §14 | Identify selected evaluations, the two default test imports and the separate slow checks. |
| X1 Wrong 8 | `Circuit/Masked.lean`, `Security/Gadget.lean`, `README.md`, note 03 §9 | Specify input, gate and constant probes. Separate output validity from coverage of input sources. |
| X1 Wrong 8a | Note 02 §5 | Record the one-bit pass-through example and the limits of output counting. |
| X1 Wrong 8b | Notes 03 §2.2 and 04 §2.1 | State the positive-width condition and `n ≥ 3` at order `n - 1`. Distinguish the two-share order-one evaluation. |
| X1 Misleading 9 | `Foundations/Count.lean`, `Security/{Encoding,Notions}.lean`, `README.md`, note 03 | Require nonempty experiments for probabilities and a surjective decoder for sampling every secret. Explain the empty count comparison. |
| X1 Misleading 9a | `Security/Encoding.lean`, note 03 §7 | Separate uniform fibre sampling, uniform marginals and the group hypothesis of arithmetic privacy. |
| X1 Misleading 10 | `Security/Simulatable.lean`, `README.md`, note 03 §6 | State the inhabited value hypothesis, total completion, fresh tape and unrestricted cost. Describe the two-stage rule. |
| X1 Misleading 11 | `Security/Relations.lean`, `Gadgets/Linear.lean`, `Circuit/Basis.lean`, note 03 §8 | Include the output-index condition and the decoding rule for affine constants. |
| X1 Misleading 12 | `Security/Composition.lean`, `README.md`, note 03 §3.1 | Specify one intermediate sharing for NI and SNI. The tight rule covers both stages. The reuse rule gives NI and assumes only SNI of the transform. |
| X1 Misleading 13 | `Gadgets/Linear.lean` | Describe equality of joint output laws across fixed inputs in `refreshMasks_outputs_simulatable`. |
| X1 Misleading 14 | `Gadgets/HighOrderB2A.lean`, note 02 §§6, 13 and 14 | Distinguish recursive gates, the outer constant, declared words and numerical recurrences. Record the gap even after charging fresh words. |
| X1 Misleading 15 | `Complexity/Measures.lean`, `README.md`, note 01 §9 | Define depth over all gates, width at program boundaries and AND count for the given Boolean program. |
| X1 Misleading 16 | `Complexity/{Recurrence,Asymptotics}.lean` | State the precise lower and upper bounds and the positivity requirements for exponential growth. |
| X1 Misleading 17 | `Gadgets/Goubin.lean` | Give the single-wire law with uniform independent sampling and the existential quantifier on the second operand. |
| X1 Misleading 18 | `Foundations/{Count,XorAffine}.lean`, `Security/Notions.lean`, `README.md` | Identify the supplied decision procedures, required data and the list quantifier in the degree predicate. |
| X1 Weak 19 | `Complexity/LowerBound.lean`, `README.md` | Document omitted and repeated input sources in the admissible class of each minimum. |
| X1 Weak 20 | `Security/Notions.lean`, `Gadgets/BCZSimulation.lean`, note 03 §7 | Separate decoding from an output law. At budget equality BCZ allows up to `n` positions or the XOR of all `n + 1` inputs. |
| X1 Cosmetic 21 | [Proof report](../proofs/REPORT.md), `Gadgets/{Linear,Mult,Goubin}.lean` | Record both completed passes and current totals. Distinguish the mask shift from its permutation. State input agreement and the private refresh range. |
| X1 Cosmetic 22 | `Gadgets/{Goubin,Mult}.lean` | Describe both B2A outputs, the three equations at distinct values and the existence of the ISW wire. |
| X1 later sections | `Security/{Gadget,Notions,Composition}.lean`, `README.md`, notes 02 and 03 | Include labelled joint observations, aliases, product tapes, empty cases, actual budgets, whole-sharing maps and word cost units. |
| X2 1, 2 and 3 | Notes 03 §8(b), 04 §2 and 05 §2.1 | Give the precise uniformity and word bounds. Separate the two three-share evaluations by order and specify when the third mask is formed. |
| X2 4, 5 and 15 | Notes 02 §5, 04 §§6 and 9, 05 §2.2 | Use positive widths and packed operands. Require positive Boolean input share counts and two free arithmetic shares for A2B. Give separate total gate and AND bounds. |
| X2 6 and 7 | Notes 03 §§1, 2, 6, 8 and 9, 05 §2.3 | Distinguish binary intersection from existence of a least support. Give all hypotheses for the NI equivalence and the infinite case. |
| X2 8 | Notes 03 §§1.7 and 2.1, 05 §2.3 | State PINI order extension for a common share count and finite output family. |
| X2 9 and 10 | Notes 03 §§2.2 and 8(c), 05 §2.3 | Identify the domains of the components, permutation assumptions and independent parity input laws. Mark the combined claims as unproved. |
| X2 11 | Notes 03 §9, 04 §1.2 and 05 §2.4 | Give both matrix conditions and the NI randomness bound with pointwise correctness, `d + 1` shares and observable tape coordinates. |
| X2 12 | Note 05 §3.1 | Preserve the two AND gates and one-bit observation model. Identify which properties of the two-bit program were evaluated. |
| X2 13 and 14 | Note 03 §§1.16 and 4 | Specify the common wire set, prescribed input law, admissible tests, recovery and unchanged budgets. |
| X2 15 | Research index, notes 02 §2, 03 §§2, 3, 6 and 7, 04 §§4 and 9 | Give the BCZ initial condition, simulation assumptions, chain hypotheses, two product divisibility results and order-one compression argument. Separate publication labels from local evidence. |

## Findings not applied

None. The cited declarations support the corrections. Counts in the documentation
refer to the wider selector. The original measurements remain in the two reviews.

## The audit

`isAudited` looks up the defining module with `env.getModuleIdxFor?`.
It selects the constant exactly when the module name has root `Masking`.
The selection includes private declarations, generated proofs, instances and other
constant kinds. `Lean.collectAxioms` checks transitive dependencies against the same
allowlist of `propext`, `Classical.choice` and `Quot.sound`.

| Selector | Command | Examined | Uses `sorry` | Other disallowed axioms | Exit code |
| --- | --- | ---: | ---: | ---: | ---: |
| Before | `lake exe audit` | 841 | 0 | 0 | 0 |
| Before | `lake exe audit --sorry` | 841 | 0 | 0 | 0 |
| After | `lake exe audit` | 1806 | 0 | 0 | 0 |
| After | `lake exe audit --sorry` | 1806 | 0 | 0 | 0 |
| After | `lake exe audit --list` | 1806 | 0 | 0 | 0 |

The increase is 965 constants. X1 counted 570 private declarations including 485
theorems, 313 other internal details and 82 constants of other kinds in this difference.
The compiled inventory in [Trust.lean](../../MaskingTest/Review/X1/Trust.lean) selected
all 1806 constants and all 30 instances after the change. No forbidden dependency was found.
The inventory also printed Lean's unsafe flag on the generated `ctorIdx._impl` constants
for `BoolOp`, `WordOp`, `ModOp` in `Masking.Circuit.Basis` and `ISW.Mode`, `ISW.Tag`
in `Masking.Gadgets.Mult`. The audit included all five. The flag describes generated
code. The library source contains no `unsafe` declaration.

`--sorry` filters the detail listing. Both violation counts still affect the exit code.
The audit reads compiled dependencies within the import closure. It does not replay
kernel checking or enforce source syntax restrictions.

## Proposed statement changes

No finding requires a change to a `Masking` declaration. X1 Weak 19 identifies a
different domain for bounds restricted to complete layouts. The exact predicates
for that domain, in the context of `Masking/Complexity/LowerBound.lean`, are

```lean
fun c => IsProbingSecureImpl I encIn encOut f t c ∧ c.Complete
fun c => IsNIImpl I encIn encOut f t c ∧ c.Complete
fun c => IsSNIImpl I encIn encOut f t c ∧ c.Complete
```

These expressions would restrict the respective arguments of `minCost`.
`missing_input` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean) shows
why this would change the class of admissible circuits. The current definitions
and all uses of them remain unchanged.

## Not done and open points

* The general degree and transfer arguments, the mixed-difference bound, the general abelian group refresh proof, the output probe reclassification and the compression argument are **not proved in Lean** here. The notes identify the kernel results and the finite evaluations separately.
* The combined fan-out claims, their minimality and the larger-width remark in note 05 §3.1 are **not proved**. The checks cover the named components or fixed parameters.
* The exact wording of the primary papers, Coron's random count, the remaining BCZ operation charges and hardware register costs remain unverified. The work used local sources only.
* `MaskingTest.Slow` is outside the requested build and was not run. No new test or library module was added. The checks cover this base worktree.

## Sources

* **V**. Local `README.md`, `Masking.lean`, `MaskingTest.lean`, `Audit.lean`, `lakefile.lean`, [X1](X1.md), [X2](X2.md), [the proof report](../proofs/REPORT.md), the research index and notes 01 through 05, and all 16 [review modules](../../MaskingTest/Review/). The literature labels describe the original search.
* **D**. Comparisons with the cited library declarations and original test guards, the selector change and the local build and audit measurements. Kernel evidence consists of the named theorems and examples. The compiler executes `#guard` and `#eval`, including the inventory.
* **M**. No literature statement from memory.

## How to check

Run the commands separately in the worktree root.

```text
lake build audit
lake build Masking MaskingTest audit
lake exe audit
lake exe audit --sorry
lake exe audit --list
lake build MaskingTest.Review.X1.Semantics
lake build MaskingTest.Review.X1.Circuits
lake build MaskingTest.Review.X1.Costs
lake build MaskingTest.Review.X1.Decisions
lake build MaskingTest.Review.X1.Trust
lake build MaskingTest.Review.X2.Uniform
lake build MaskingTest.Review.X2.Refresh
lake build MaskingTest.Review.X2.Arithmetic
lake build MaskingTest.Review.X2.Simulation
lake build MaskingTest.Review.X2.Support
lake build MaskingTest.Review.X2.Components
lake build MaskingTest.Review.X2.Multiplication
lake build MaskingTest.Review.X2.Conversion
lake build MaskingTest.Review.X2.Observations
lake build MaskingTest.Review.X2.Derivations
lake build MaskingTest.Review.X2.PiniProduct
git diff --check
```

All 16 named builds passed. The full build and the default audit printed these final lines.

```text
Build completed successfully (3868 jobs).
declarations examined: 1806
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

## Deviations from the rules

None.
