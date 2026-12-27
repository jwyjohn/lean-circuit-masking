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

This version is the framework skeleton.
All definitions are complete and the library compiles.
Most theorems have a statement and no proof: the proof is `sorry`.
The work on the proofs is in progress.

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Dependencies | Mathlib `v4.37.1`, CSLib `v4.37.1` |
| Declarations | 580 |
| Declarations that use `sorry` | 257 |
| Declarations that use an axiom outside the trust policy | 0 |

The command `lake exe audit` gives the current values.

Each theorem statement about a concrete gadget agrees with a check by evaluation on small parameters.
See [MaskingTest](MaskingTest.lean).

## Build

Install [elan](https://github.com/leanprover/elan). Then:

```
lake exe cache get
```

```
lake build
```

The first command downloads the compiled files of Mathlib.

To run the checks by evaluation:

```
lake build MaskingTest
```

To run the axiom audit:

```
lake exe audit
```

Use `lake exe audit --sorry` to print each declaration that uses `sorry`.

## Layout

| Directory | Contents |
| --- | --- |
| `Masking/Foundations` | Counting semantics for uniform randomness (`count`, `SameDist`, `IsUniform`). XOR-affine functions and algebraic degree. Carry chains and borrow chains. |
| `Masking/Circuit` | Gate bases (`boolSignature`, `wordSignature k`, `modSignature q`). A total builder for straight-line programs (`BuildM`). Masked circuits (`MaskedCircuit`) and their gadgets (`MaskedCircuit.toGadget`). |
| `Masking/Security` | Gadgets (`Gadget`) with sequential composition, parallel composition, and fan-out. Encodings. Perfect simulation (`Simulatable`). The notions `IsProbingSecure`, `IsNI`, `IsSNI`, `IsPINI`. Relations and composition theorems. |
| `Masking/Complexity` | Gate count, weighted size, depth, width (registers), number of random values. Asymptotic cost. Cost recurrences. Vocabulary for lower bounds (`minCost`, `niComplexity`, `sniComplexity`). |
| `Masking/Gadgets` | Share-wise XOR and addition. `RefreshMasks` and the full refresh. The ISW multiplication. The first-order AND gadget with domain-oriented masking. The conversions of Goubin. The high-order conversion of Bettale, Coron, and Zeitoun. |
| `MaskingTest` | Checks by evaluation with `#guard`. |
| `Audit.lean` | The axiom audit program. |

## Design

### Two levels

A **gadget** (`Masking.Gadget`) is the semantic model.
It gives the value of each wire as a function of the input shares and of the random values.
All security notions are properties of a gadget.

A **masked circuit** (`Masking.MaskedCircuit`) is the syntactic model.
It is a straight-line program of CSLib (`Cslib.Circuits.Program`) together with a layout of the shares and of the random values.
The function `MaskedCircuit.toGadget` gives its gadget. The probes are the wires of the program.

### Counting semantics

The random values of a gadget are uniform on a finite type.
Thus a probability is a number of random values divided by the size of the type.
The library compares two distributions with natural numbers only (`Masking.SameDist`).
The definitions do not use real numbers or measure theory.

### Simulation without a simulator

An observation is simulatable from a set `S` of input shares when its distribution is the same for each two inputs that agree on `S` (`Masking.Simulatable`).
The statement `Masking.simulatable_iff_exists_simulator` gives the equivalence with the usual definition that has a simulator.

### Decidable notions

Each security notion is decidable when the types are finite.
The decision procedure is exhaustive. It is usable for very small gadgets only.

### A total builder

The builder `Masking.BuildM` adds one gate at a time and uses natural numbers as wire identifiers.
It needs no proofs in the definition of a circuit.
A reference to a wire that does not exist clears the flag `ok`.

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

The library states that this circuit is first-order probing secure for each word size, and that it is not non-interfering for two or more bits:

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
- The checks in `MaskingTest` are evaluations by the compiler. They are not proofs. No theorem uses them.
- The program `lake exe audit` examines the policy.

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
