# lean-circuit-masking

A Lean 4 framework for masked circuits in the probing model.

The framework gives:

- a circuit model with gate bases for bits, for words modulo `2 ^ k`, and for integers modulo `q`;
- the definitions of the security notions: probing security, NI, SNI, PINI;
- the statements of the relations between these notions and of the composition theorems;
- cost measures for time, space, and randomness, with tools for asymptotic cost and for cost recurrences;
- known gadgets and the theorems of known work: the conversions of Goubin, refresh gadgets, the ISW multiplication, and the high-order conversion of Bettale, Coron, and Zeitoun.

The project uses Lean 4 only. It has no code in other programming languages.

## Status

All definitions are complete and the library compiles.
The Lean kernel checks the proof of each theorem.
No declaration uses `sorry`, and the library obeys the trust policy.

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Dependencies | Mathlib `v4.37.1`, CSLib `v4.37.1` |
| Imported `Masking` constants examined | 1806 |
| Declarations that use `sorry` | 0 |
| Declarations that use an axiom outside the trust policy | 0 |

The command `lake exe audit` gives the current values.

SNI and PINI each imply NI (`IsSNI.isNI`, `IsPINI.isNI`).
NI implies probing security when the input encoding is private at the same order (`IsNI.isProbingSecure`).
The sequential rules `IsNI.comp` and `IsSNI.comp` connect one intermediate sharing.
`IsPINI.comp` allows any finite number of intermediate sharings with a common share count at every interface.
Each rule uses independent randomness for the two stages.

The gadget theorems use `n` shares and words of width `k` unless the table specifies a fixed size.
Subtraction on natural numbers gives order zero for `n - 1` when `n ≤ 1`.

| Gadget | Proved property | Theorem |
| --- | --- | --- |
| Share-wise XOR and addition | NI and PINI at every order | `xorGadget_isNI`, `xorGadget_isPINI`, `addGadget_isNI`, `addGadget_isPINI` |
| Goubin conversions, two shares | Probing security at order one for every width | `goubinB2A_isProbingSecure`, `goubinA2B_isProbingSecure` |
| Refreshed B2A, two shares | SNI at order one for every width | `goubinSNI_isSNI` |
| Simple refresh | NI and PINI at every order | `refreshMasks_isNI`, `refreshMasks_isPINI` |
| Full refresh and bitwise ISW multiplication | SNI at order `n - 1` | `fullRefresh_isSNI`, `iswMul_isSNI` |
| Domain-oriented AND, two Boolean shares | SNI and probing security at order one | `domAnd_isSNI`, `domAnd_isProbingSecure` |
| Bettale, Coron and Zeitoun (BCZ) conversion | Correctness and SNI at order `n - 1` for `n ≥ 1` | `bczB2A_implements`, `bczB2A_isSNI` |

The library also proves five negative results.

| Theorem | Property that fails | Parameters |
| --- | --- | --- |
| `xorGadget_not_isSNI` | SNI at order one | `n ≥ 1`, `k ≥ 1` |
| `refreshMasks_three_not_isSNI` | SNI at order two | `n = 3`, `k ≥ 1` |
| `goubinB2A_not_isNI` | NI at order one | `n = 2`, `k ≥ 2` |
| `domAnd_not_isPINI` | PINI at order one | Two Boolean shares |
| `iswMul_not_isPINI` | PINI at order one | `n ≥ 2`, `k ≥ 1` |

[MaskingTest](MaskingTest.lean) checks selected statements by evaluation at small parameters.
The report on the proofs is in [docs/proofs/REPORT.md](docs/proofs/REPORT.md).

## Build

Install [elan](https://github.com/leanprover/elan). Then:

```
lake exe cache get
```

```
lake build
```

The first command downloads the compiled files of Mathlib.

The default test build runs `MaskingTest.Circuits` and `MaskingTest.Security`.

```
lake build MaskingTest
```

The separate command `lake build MaskingTest.Slow` checks refresh and ISW security.
Modules under `MaskingTest/Review/` build by name.

To run the axiom audit:

```
lake exe audit
```

`lake exe audit --list` lists both kinds of violation.
`lake exe audit --sorry` lists only declarations that use `sorry`.
Both options print the totals and return a failure status for either kind of violation.

## Layout

| Directory | Contents |
| --- | --- |
| `Masking/Foundations` | Counting semantics for uniform randomness (`count`, `SameDist`, `IsUniform`). XOR-affine functions and algebraic degree. Carry chains and borrow chains. |
| `Masking/Circuit` | Gate bases (`boolSignature`, `wordSignature k`, `modSignature q`). A total builder for straight-line programs (`BuildM`). Masked circuits (`MaskedCircuit`) and their gadgets (`MaskedCircuit.toGadget`). |
| `Masking/Security` | Gadgets (`Gadget`) with sequential composition, parallel composition, and fan-out. Encodings. Perfect simulation (`Simulatable`). The notions `IsProbingSecure`, `IsNI`, `IsSNI`, `IsPINI`. Relations and composition theorems. |
| `Masking/Complexity` | Gate count, weighted size, depth, width and declared random inputs. Asymptotic cost, recurrences and definitions for lower bounds (`minCost`, `niComplexity`, `sniComplexity`). |
| `Masking/Gadgets` | Share-wise XOR and addition. `RefreshMasks` and the full refresh. The ISW multiplication. The first-order AND gadget with domain-oriented masking. The conversions of Goubin. The high-order conversion of Bettale, Coron, and Zeitoun. |
| `MaskingTest` | Compiled checks and separate review modules with kernel proofs and evaluations. |
| `Audit.lean` | The axiom audit program. |
| `docs/proofs` | The report on the proofs. |
| `docs/research` | Notes on the literature: formal verification of masking, conversion algorithms, security notions, lower bounds, and possible research directions. |

## Design

### Two levels

A **gadget** (`Masking.Gadget`) is the semantic model.
It gives the value of each wire as a function of the input shares and of the random values.
The wire set is part of the specification. Output positions may name the same wire.
An observation reads the joint values of the selected wires on a single random tape.
Each word probe reads the whole word.
All security notions are properties of a gadget.

A **masked circuit** (`Masking.MaskedCircuit`) is the syntactic model.
It is a straight-line program of CSLib (`Cslib.Circuits.Program`) together with a layout of the shares and of the random values.
The function `MaskedCircuit.toGadget` gives its gadget.
A probe selects a program input, a gate output or the constant wire `none`, which reads `default`.
`WellFormed` requires every output position to select a program wire.
`Complete` requires a program input for every declared share and random value.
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

An observation is simulatable from `S` when its distribution agrees on any two full input tuples that agree on `S` (`Masking.Simulatable`).
For inhabited share values, `Masking.simulatable_iff_exists_simulator` proves equivalence with a function of the selected shares and fresh randomness of type `R`.
The theorem places no resource bound on that function.

NI allows as many shares of each input as there are probes.
SNI counts separate output positions towards the total budget and only internal probes towards the input allowance.
PINI requests common output indices and allows those indices plus at most one extra index per internal probe on all inputs.
All four security notions hold at order zero.

### Decidable notions

The library supplies decision procedures for the four security notions, `SameDist`, `IsUniform`, `IsXorLinear` and `IsXorAffine`.
Exhaustive evaluation needs the required `Fintype` and `DecidableEq` instances and executable functions.
`HasXorDegreeLE` quantifies over lists of a specified length.

### A total builder

The builder `Masking.BuildM` adds one gate at a time and uses natural numbers as wire identifiers.
It needs no proofs in the definition of a circuit.
Invalid gate arguments, a wrong arity or a failed `getWire` lookup clear `ok`.
`freshRand` and `freshRands` return identifiers starting at the supplied base plus the allocation counter.
The caller supplies the random input base, `randId m nI 0` in the standard layout.
`MaskedCircuit.buildOk` checks `ok`, the counter, the output list lengths and the resolution of every output identifier.
It does not check which random inputs the program reads.

### Cost units

`size` counts every gate, including constants and unused gates. Inputs, aliases and output selections cost no gates.
Depth is the maximum weighted depth over all gates. Width is the peak number of live wires at step boundaries in program order.
`andCount` counts AND gates in the given Boolean program.
The two word-level nonlinear counts charge symbols outside fixed lists of affine operations.
`randCount` counts declared random values, including unused ones. Each uniform word supplies `k` random bits.
The complexity minima require valid outputs and permit omitted or repeated input sources.
A minimum restricted to complete layouts needs `c.Complete` in the admissibility predicate.

## Example

Goubin's conversion from Boolean masking to arithmetic masking has 7 gates for each word size:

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

- A theorem in `Masking` can use these axioms only: `propext`, `Classical.choice`, `Quot.sound`.
- A final result has no `sorry`.
- A result that uses `native_decide` or `bv_decide` is not in the library `Masking`. It goes into a different library with a clear name.
- The compiler runs `#guard` and `#eval` checks. The Lean kernel checks the separate theorems and examples in the review modules.

`lake exe audit` imports the compiled library and checks transitive axiom dependencies with `Lean.collectAxioms`.
It examines every imported constant whose defining module has root `Masking`, including private declarations, generated proofs and instances.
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
