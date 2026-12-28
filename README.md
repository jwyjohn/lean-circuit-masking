# lean-circuit-masking

This Lean 4 library models masked circuits on bits, words modulo 2^k and integers modulo q.
It defines probing security, non-interference (NI), strong non-interference (SNI)
and probe-isolating non-interference (PINI). It also models random probes and glitches.
The library proves composition rules and cost bounds and supplies verified decision procedures.
All project code is Lean 4.

## Status

All definitions are complete and the library compiles.
The Lean kernel checks the proof of each theorem.
The library obeys the trust policy.

| Item | Value |
| --- | --- |
| Lean toolchain | leanprover/lean4:v4.37.1 |
| Dependencies | Mathlib v4.37.1, CSLib v4.37.1 |
| Library modules | 207 modules under Masking/ and the root module Masking, 208 in total |
| Individual test modules | 86 in the default group and 15 in the separate group |
| Imported Masking constants examined | 10989 |
| Declarations that use sorry | 0 |
| Declarations that use an axiom outside the trust policy | 0 |

The audit command in [Build](#build) reports the current counts.
Library names without a project prefix are relative to the Masking namespace.

SNI and PINI each imply NI (`IsSNI.isNI`, `IsPINI.isNI`).
NI implies probing security when the input encoding is private at the same order (`IsNI.isProbingSecure`).
The sequential rules `IsNI.comp` and `IsSNI.comp` connect one intermediate sharing.
`IsPINI.comp` allows any finite number of intermediate sharings with a common share count at every interface.
Each rule uses independent randomness for the two stages.

The gadget theorems use n shares and words of width k unless a row specifies a fixed size.
Subtraction on natural numbers gives order zero for n − 1 when n ≤ 1.

| Gadget | Proved property | Theorem |
| --- | --- | --- |
| Share-wise XOR and addition | NI and PINI at every order | `xorGadget_isNI`, `xorGadget_isPINI`, `addGadget_isNI`, `addGadget_isPINI` |
| Goubin conversions, two shares | Probing security at order one for every width | `goubinB2A_isProbingSecure`, `goubinA2B_isProbingSecure` |
| Refreshed B2A, two shares | SNI at order one for every width | `goubinSNI_isSNI` |
| Simple refresh | NI and PINI at every order | `refreshMasks_isNI`, `refreshMasks_isPINI` |
| Full refresh and bitwise ISW multiplication | SNI at order n − 1 | `fullRefresh_isSNI`, `iswMul_isSNI` |
| Domain-oriented AND, two Boolean shares | SNI and probing security at order one | `domAnd_isSNI`, `domAnd_isProbingSecure` |
| Bettale, Coron and Zeitoun (BCZ) conversion | Correctness and SNI at order n − 1 for n ≥ 1 | `bczB2A_implements`, `bczB2A_isSNI` |

The following five examples show that a gadget can fail a security notion.

| Theorem | Property that fails | Parameters |
| --- | --- | --- |
| `xorGadget_not_isSNI` | SNI at order one | n ≥ 1, k ≥ 1 |
| `refreshMasks_three_not_isSNI` | SNI at order two | n = 3, k ≥ 1 |
| `goubinB2A_not_isNI` | NI at order one | n = 2, k ≥ 2 |
| `domAnd_not_isPINI` | PINI at order one | Two Boolean shares |
| `iswMul_not_isPINI` | PINI at order one | n ≥ 2, k ≥ 1 |

[MaskingTest](MaskingTest.lean) evaluates selected statements about concrete gadgets at small parameters.
The [base proof report](docs/proofs/REPORT.md) covers the original library.
The [integration report](docs/integration.md) gives the combined results and test times.

## Results of the directions

B2A converts Boolean shares to arithmetic shares. A2B converts arithmetic shares to Boolean shares.
The rows use n shares and width k unless stated otherwise.

| Direction | Result | Evidence |
| --- | --- | --- |
| A1 | A correct Boolean refresh with SNI at order n − 1 needs at least n − 1 random words for k ≥ 1. Three shares attain the bound at order two. | Kernel proofs `MaskedCircuit.le_randCount_of_xorRefresh`, `sniComplexity_xorRefresh_three` |
| A2 | Correct A2B with at least two input shares needs at least k − 1 bit AND gates in the packed bit model. | Kernel proof `le_andCount_of_a2b` |
| A3 | Simulation is closed under binary intersection for any input index type. For finite input indices, `simSupport` is the least simulation family. | Kernel proofs `Simulatable.inter`, `simulatable_iff_simSupport_subset` |
| A4 | Over a finite nontrivial commutative ring, correct multiplication with d + 1 additive shares and order d NI needs at least d independent uniform ring elements on the random tape. | Kernel proof `MultRandomness.le_randomness_of_isNI` |
| B1 | Two-share B2A on bits or words needs no fresh randomness for one-probe security at any width. | Kernel proofs `RandomFreeB2A.bitB2A_isRandomFree`, `RandomFreeB2A.wordB2A_isRandomFree` |
| B3 | For one-probe secure two-share A2B the minimum word gate count is zero for k ≤ 1 and at least three for k ≥ 2. Four gates suffice at width two and 5k + 3 suffice for k ≥ 3. | Kernel proofs `a2bGateComplexity_eq_zero`, `three_le_a2bGateComplexity`, `a2bGateComplexity_two_le`, `a2bGateComplexity_le_short`. The exact width-two minimum of four uses compiled search and a paper argument. |
| B4 | PINI composes across different share counts with matching domain labels. Two-share B2A and A2B with one fresh word satisfy PINI at every order and width. | Kernel proofs `IsPINIOn.comp`, `goubinB2AOneRand_isPINI`, `goubinA2BOneRand_isPINI` |
| B5 | Over `wordSignature`, a four-share 3-SNI Boolean refresh costs four random bits at k = 1 and three words at k ≥ 2. At positive widths, three words suffice with precomputed masks exactly when k ≥ 3. | Kernel proofs `Joined.sniComplexity_xorRefresh_four_one`, `Joined.sniComplexity_xorRefresh_four`, `exists_precomputed_refresh_iff` |
| C1 | At order t, networks of PINI cells preserve PINI with arbitrary fan-out. NI cells preserve NI under `Network.SinglePath` with SNI at marked cells. | Kernel proofs `Network.isPINI`, `Network.isNI_of_singlePath` |
| C2a | Coron's B2A and the ripple-adder A2B satisfy SNI at order n − 1 for every width. | Kernel proofs `coronB2A_isSNI`, `cgvA2B_isSNI` |
| C2b | Two-share prefix A2B protects against one probe at every width and fails order-one NI for k ≥ 2. With at least two positive-width chunks, the two-share Coron and Tchulkine table circuit protects against one probe and the Debraize circuit fails. | Kernel proofs `ksA2B_isProbingSecure`, `ksA2B_not_isNI`, `ctA2B_isProbingSecure`, `debraizeA2B_not_isProbingSecure` |
| C2c | For k ≥ 1 and q ≥ 1, B2A modulo q satisfies SNI at order n − 1 for both bit and word inputs. | Kernel proofs `secB2A_isSNI`, `secB2AWord_isSNI` |
| C3 | HPC2 satisfies glitch-robust PINI at every share count and order. The two-share DOM AND without registers fails glitch-robust probing security at order one. | Kernel proofs `hpc2Shares_isRobustPINI`, `domAnd_not_isRobustProbingSecure` |
| C4 | For two shares and k ≥ 1, with all circuit wires leaking independently at probability 0 < p < 1, `goubinB2A` has lower failure probability than `goubinSNI`. | Kernel proof `goubinB2A_failureFn_lt_goubinSNI` |
| D | The [technical report](docs/paper/report.md) and [index](docs/paper/theorems.md) document 512 library theorems and 20 test theorems, including BCZ at order n − 1 for n ≥ 1. | Documentation of kernel proofs including `bczB2A_isSNI` |
| X1 | A circuit can have valid outputs and omit an input. At width zero every gadget satisfies SNI at every order. The inventory checks the audit selection. | Kernel proofs in tests `MaskingTest.Review.X1.missing_input`, `MaskingTest.Review.X1.zero_width_sni`. Evaluation for the inventory. |
| X2 | For n + 1 Boolean shares and k ≥ 1, a correct order-n SNI refresh uses at least n random words. | Kernel proof in tests `MaskingTest.Review.X2.refresh_words` |
| X3 | Two-share A2B admits a one-probe secure circuit with no fresh words at every width and a parallel circuit with at most one fresh word. | Kernel proofs `A2BCostAlt.Serial.randomness_minimum`, `A2BCostAlt.fast_spec` |
| X4 | For two Boolean shares and k ≥ 1, secure binary gates without fresh bits reach exactly the bits independent of the secret. | Kernel proof `RandomFreeB2AAlt.reachable_iff_independent` |
| X5 | Two-share B2A achieves order-one SNI with one fresh word at every width. This cost is minimal for k ≥ 1. | Kernel proofs `oneWordB2A_isSNI`, `b2a_sni_randCount_eq_one` |
| X6 | The four standard circuit decisions agree with the definitions for every order and supported interpretation. PINI uses equal share counts. | Kernel proofs `fastIsProbingSecure_iff`, `fastIsNI_iff`, `fastIsSNI_iff`, `fastIsPINI_iff` |

The combined kernel proofs give a logarithmic upper bound on `a2bGateComplexity`
(`Joined.a2bGateComplexity_isBigOAtTop`). The prefix circuit costs fewer than
5k + 3 gates exactly when k ≥ 27 (`Joined.ksA2B_size_lt_shortBound_iff`).
For k ≥ 3 the circuit with shared products meets both bounds
(`Joined.a2bGateComplexity_bounds`, `Joined.reuse_le_min`). It uses 78 gates
at width 32 (`A2BCostAlt.reuse_32`). Without negation, addition or subtraction,
the minimum is at least twice the ceiling of the base-two logarithm for positive k
(`Joined.restrictedCost_bounds`). The constant-cost question for the full basis remains open.

## Build

Install [elan](https://github.com/leanprover/elan). In a fresh checkout,
download the compiled files of Mathlib and build the library.

```sh
lake exe cache get
lake build
```

Build the library, the [default test group](MaskingTest.lean) and the audit executable together.

```sh
lake build Masking MaskingTest audit
```

The [separate group](MaskingTest/Slow2.lean) covers the longer refresh and multiplication
checks, searches, gate minima, random probing, decision comparisons and the trust inventory.
The default group compiles the benchmark without running it. The benchmark and audit
both define a program entry point, so the trust inventory imports the audit in the separate group.

```sh
lake build MaskingTest.Slow2
```

Each test also builds by name. The following example checks the cross-direction results.

```sh
lake build MaskingTest.Tools.FastCheck.Cross
```

Run the audit after the library build. The second command lists declarations that use
sorry. The third lists both kinds of violation. All three print totals and return a
failure status for either kind of violation.

```sh
lake exe audit
lake exe audit --sorry
lake exe audit --list
```

## Layout

The [library import list](Masking.lean) groups the modules by directory.

| Directory | Contents |
| --- | --- |
| Masking/Foundations | Counting semantics for uniform randomness (`count`, `SameDist`, `IsUniform`), XOR-affine functions, algebraic degree, carries and borrows. |
| Masking/Circuit | Gate bases (`boolSignature`, `wordSignature`, `modSignature`), a total builder (`BuildM`), masked circuits (`MaskedCircuit`) and their gadgets (`MaskedCircuit.toGadget`). |
| Masking/Security | Gadgets, encodings, simulation, the four standard notions and composition rules. Folklore covers least simulation sets, loose NI and fan-out. MixedPINI covers share domains and conversions. |
| Masking/Composition | Networks of cells, correctness, PINI, NI and SNI under graph conditions, and counterexamples. |
| Masking/Complexity | Gate count, weighted size, depth, width and declared random inputs. Asymptotic cost, recurrences and minima (`minCost`, `niComplexity`, `sniComplexity`). |
| Masking/Gadgets | Share-wise XOR and addition, refresh, ISW multiplication, DOM AND, Goubin and BCZ. The conversion directories are Coron17, CGV14, KoggeStone, TableA2B and ModQ. |
| Masking/LowerBounds | Refresh and multiplication randomness, bit AND counts for addition and conversion, and matching constructions. |
| Masking/RandomProbing | Failure sets, `failureCoeff`, `failureFn`, `IsRandomProbingSecure`, composition and exact counts for Goubin circuits. |
| Masking/Robust | Extended probes, registers, transitions, composition and glitch-robust multiplication. |
| Masking/Tools/FastCheck | Verified finite decisions with shared circuit evaluations, histograms, bitwise reduction and batched SNI. |
| Masking/Explore | Conversions with zero or one fresh word, output distributions and joint results in Joined, Joined2 and Joined3. |
| Masking/Explore/A2BCost | Two-share A2B gate minima, uniform programs, necessary operations, randomness reduction and small circuits. |
| Masking/Explore/A2BCostAlt | Serial and parallel A2B circuits, parameter minima and gate bounds without arithmetic. |
| Masking/Explore/Refresh4 | Four-share refresh, precomputed masks, XOR-affine observations and randomness minima. |
| MaskingTest | Compiled evaluations and kernel proofs in two groups. Explore/A2BCost searches small circuits. Tools/FastCheck/Cross2 checks one-probe security with additive inputs. |
| Audit.lean | The axiom audit program. |
| docs/proofs | Base proof report and helper lemmas. |
| docs/research | Literature notes on verification, conversions, security notions, lower bounds and research directions. |
| docs/directions, docs/reviews, docs/paper | Direction reports, independent reviews and the technical report. |

## Design

### Two levels

A **gadget** (`Masking.Gadget`) is the semantic model.
It gives the value of each wire as a function of the input shares and of the random values.
The wire set is part of the specification. Output positions may name the same wire.
An observation reads the joint values of the selected wires on a single random tape.
Each word probe reads the whole word.
The standard notions `IsProbingSecure`, `IsNI`, `IsSNI` and `IsPINI` are properties of a gadget.
In the robust model a probe observes an extended set of wires. A `RegisterCircuit`
determines this set from the combinational logic and register positions.

A **masked circuit** (`Masking.MaskedCircuit`) is the syntactic model.
It is a straight-line program of CSLib (`Cslib.Circuits.Program`) together with a layout of the shares and of the random values.
The function `MaskedCircuit.toGadget` gives its gadget.
A probe selects a program input, a gate output or the constant wire `Option.none`, which reads `default`.
`MaskedCircuit.WellFormed` requires every output position to select a program wire.
`MaskedCircuit.Complete` requires a program input for every declared share and random value.
The standard builder gives a complete layout. Other layouts can omit or repeat sources.

### Counting semantics

On a nonempty finite sample space a probability is a count divided by the size of the space.
The library compares two distributions with natural numbers only (`Masking.SameDist`).
It cross-multiplies counts by the sample sizes. A comparison with an empty space always holds.
For the probability interpretation of probing security, assume a surjective input decoder and nonempty gadget randomness.
The experiment samples each input independently and uniformly from the tuples that decode to its secret.
It samples the gadget tape independently and uniformly. Zero random ports give one possible tape.
`Implements` checks decoded correctness for every tuple and tape. Output sampling laws require separate proofs.

### Simulation without a simulator

An observation is simulatable from a family of share sets S when its distribution agrees on any two full input tuples that agree on S (`Masking.Simulatable`).
For inhabited share values, `Masking.simulatable_iff_exists_simulator` proves equivalence with a function of the selected shares and fresh randomness of type R.
The theorem places no resource bound on that function.

NI allows as many shares of each input as there are probes.
SNI counts separate output positions towards the total budget and only internal probes towards the input allowance.
PINI requests common output indices and allows those indices plus at most one extra index per internal probe on all inputs.
All four security notions hold at order zero.

### Decidable notions

The library supplies decision procedures for the four security notions, `SameDist`, `IsUniform`, `IsXorLinear` and `IsXorAffine`.
Exhaustive evaluation needs the required `Fintype` and `DecidableEq` instances and executable functions.
`HasXorDegreeLE` quantifies over lists of a specified length.
The verified circuit decisions use `FastCheck.Model` with built-in interpretations for bit and word circuits.

### A total builder

The builder `Masking.BuildM` adds one gate at a time and uses natural numbers as wire identifiers.
It needs no proofs in the definition of a circuit.
Invalid gate arguments, a wrong arity or a failed `getWire` lookup clear `BuildState.ok`.
`freshRand` and `freshRands` return identifiers starting at the supplied base plus the allocation counter.
The caller supplies the random input base. The standard layout uses `randId` with the number of input sharings, the shares per input and index zero.
`MaskedCircuit.buildOk` checks `BuildState.ok`, the counter, the output list lengths and the resolution of every output identifier.
It does not check which random inputs the program reads.

### Cost units

`MaskedCircuit.size` counts every gate, including constants and unused gates. Inputs, aliases and output selections cost no gates.
Depth is the maximum weighted depth over all gates. Width is the peak number of live wires at step boundaries in program order.
`MaskedCircuit.andCount` counts AND gates in the given Boolean program.
The two word-level nonlinear counts charge symbols outside fixed lists of affine operations.
`MaskedCircuit.randCount` counts declared random values, including unused ones. Each uniform word supplies k random bits.
The complexity minima require valid outputs and permit omitted or repeated input sources.
A minimum restricted to complete layouts needs `MaskedCircuit.Complete` in the admissibility predicate.

## Example

Goubin's conversion from Boolean masking to arithmetic masking has seven gates for each word size.

```lean
def goubinB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x' := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.xor x' γ
  let t ← Word.sub t γ
  let t ← Word.xor t x'
  let g ← Word.xor γ r
  let a ← Word.xor x' g
  let a ← Word.sub a g
  let a ← Word.xor a t
  pure [[a, r]]
```

The library proves probing security at order one for every word size.
It also proves that the circuit fails NI at order one for two or more bits.

```lean
theorem goubinB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1

theorem goubinB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinB2A k).toGadget (wordInterp k)) 1
```

## Trust policy

- A theorem in Masking can use only `propext`, `Classical.choice` and `Quot.sound`.
- A final result has no sorry.
- Results that use native_decide or bv_decide belong in a separate library with a clear name.
- The compiler runs #guard and #eval checks. The Lean kernel checks the separate theorems and examples in the test modules.

The audit imports the compiled library and checks transitive axiom dependencies with `Lean.collectAxioms`.
It examines every imported constant whose defining module has root Masking, including private declarations, generated proofs and instances.
The audit reads compiled dependencies. It does not replay the kernel, check source syntax or cover files outside the import closure.
The test modules are outside this audit.

## References

- Y. Ishai, A. Sahai, D. Wagner. *Private Circuits: Securing Hardware against Probing Attacks*. CRYPTO 2003.
- L. Goubin. *A Sound Method for Switching between Boolean and Arithmetic Masking*. CHES 2001.
- M. Rivain, E. Prouff. *Provably Secure Higher-Order Masking of AES*. CHES 2010.
- G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini. *Strong Non-Interference and Type-Directed Higher-Order Masking*. CCS 2016.
- H. Groß, S. Mangard, T. Korak. *Domain-Oriented Masking: Compact Masked Hardware Implementations with Arbitrary Protection Order*. TIS 2016.
- J.-S. Coron. *High-Order Conversion From Boolean to Arithmetic Masking*. CHES 2017.
- L. Bettale, J.-S. Coron, R. Zeitoun. *Improved High-Order Conversion From Boolean to Arithmetic Masking*. TCHES 2018.
- G. Cassiers, F.-X. Standaert. *Trivially and Efficiently Composing Masked Gadgets With Probe Isolating Non-Interference*. IEEE TIFS 2020.

## License

MIT. See [LICENSE](LICENSE).
