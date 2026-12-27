# C2b: A2B with logarithmic cost, and table-based A2B with its known flaw

## Goal

1. A first-order conversion from arithmetic masking to Boolean masking (A2B) with a Kogge-Stone
   carry computation: circuit, correctness, cost `O(log k)`, first-order probing security for each
   word size `k`.
2. The table-based A2B of Coron and Tchulkine in the corrected form: a model for a table lookup,
   correctness, first-order security.
3. The flaw of the "new method" of Debraize as a negative theorem.

All three items are complete. The general theorems of items 2 and 3 are for all chunk sizes and
all numbers of chunks in the stated ranges, not only for small parameters.

**The circuit of item 1 is a reconstruction. It was not compared with the FSE 2015 paper.** See
"Sources".

## Results

"Proved" means: the kernel of Lean checked the proof. "Evaluated" means: `#guard` computed the
result. An evaluation is not a proof.

Short names for the directories: `KS` is `Masking/Gadgets/KoggeStone`, `T` is
`Masking/Gadgets/TableA2B`, `MT` is `MaskingTest/Gadgets`.

### Item 1: conversion with the Kogge-Stone recursion

| Declaration | File | Statement | Status |
|---|---|---|---|
| `ksA2B k` | `KS/Circuit.lean` | The circuit. It has 3 random words. | definition |
| `add_eq_xor_ksG`, `le_two_pow_ksRounds` | `KS/Carry.lean` | The recursion with `i` steps gives the sum of two words when `k ≤ 2 ^ i + 1`. The number `ksRounds k = max ⌈log2 (k - 1)⌉ 1` obeys this condition. | proved |
| `ksA2B_buildOk` | `KS/A2B.lean` | The builder finds no error, for each `k`. | proved |
| `ksA2B_size` | `KS/A2B.lean` | The cost is `28 * ksRounds k - 3` gates. | proved |
| `ksA2B_xorNonlinearCount` | `KS/A2B.lean` | The circuit has `8 * ksRounds k - 2` AND gates. | proved |
| `ksA2B_size_isBigOAtTop` | `KS/A2B.lean` | The cost is `O(log k)`. | proved |
| `ksA2B_size_isThetaAtTop` | `KS/A2B.lean` | The cost of this circuit has the exact order `log k`. This is not a lower bound for other circuits. | proved |
| `ksA2B_size_lt_goubinA2B_size` | `KS/A2B.lean` | For `k ≥ 27` the circuit has fewer gates than `goubinA2B k`. | proved |
| `ksA2B_output`, `ksA2B_implements` | `KS/A2B.lean` | Correctness for each `k`. | proved |
| `ksA2B_isProbingSecure` | `KS/A2B.lean` | First-order probing security for each `k`. | proved |
| `not_isNI_one_of_a2b_output` | `KS/NonInterference.lean` | Each gadget with the output share `(A + r) ⊕ r` is not 1-NI for `k ≥ 2`. | proved |
| `ksA2B_not_isNI` | `KS/A2B.lean` | The circuit is not 1-NI for `k ≥ 2`. | proved |
| `#guard` checks | `MT/KoggeStone/Eval.lean` | `buildOk` for `k = 0..39`. Cost for `k = 8, 16, 32, 64`. Correct results for `k = 0..33` with 20 pseudo-random inputs each. No gate leaks for `k = 1, 2` (all inputs). | evaluated |

Cost in gates: 81, 109, 137, 165 for `k = 8, 16, 32, 64`. Goubin's conversion in this library has
45, 85, 165, 325 gates. It uses one random word, and this circuit uses three.

### Item 2: the corrected method of Coron and Tchulkine

A word has `n` chunks with `c` bits. The word size is `c * n`.

| Declaration | File | Statement | Status |
|---|---|---|---|
| `tableSignature`, `tableInterp` | `T/Signature.lean` | The word-level basis with one more gate, `lookup`. | definition |
| `tableInterp_lookup` | `T/Signature.lean` | The value of a lookup is the entry at the address. | proved |
| `ctA2B c n` | `T/Circuit.lean` | The circuit. It computes the table and then converts the chunks. | definition |
| `ctA2B_buildOk` | `T/CoronTchulkine.lean` | The builder finds no error, for all `c` and `n`. | proved |
| `ctA2B_size` | `T/CoronTchulkine.lean` | The cost is `3 * 2 ^ c + 19 * n + 5` gates for `n ≥ 1`. A lookup counts as one gate. | proved |
| `ctA2B_output`, `ctA2B_implements` | `T/CoronTchulkine.lean` | Correctness for all `c` and `n`. | proved |
| `ctA2B_isProbingSecure` | `T/CoronTchulkine.lean` | First-order probing security for all `c` and `n`. | proved |
| `ctA2B_not_isNI` | `T/CoronTchulkine.lean` | The circuit is not 1-NI for `c * n ≥ 2`. | proved |
| `#guard` checks | `MT/TableA2B/Eval.lean` | Correct, and no wire leaks, for `(c, n)` = (1,1), (1,2), (1,3), (2,1), (2,2) (all inputs). `buildOk` for `c ≤ 3`, `n ≤ 4`. | evaluated |

**The model of the lookup.** A lookup is a gate with `2 ^ c + 1` arguments: the address and all
entries. The reasons:

* The table contains random masks. A gate with a fixed table does not model it.
* Each entry is a wire. Thus the adversary can probe each memory cell, the address, and the result.
  The computation of the table uses usual gates, and the adversary can probe them also.
* A lookup as a subcircuit of XOR gates and AND gates has intermediate values that a memory read
  does not have.

### Item 3: the "new method" of Debraize

| Declaration | File | Statement | Status |
|---|---|---|---|
| `debraizeA2B c n` | `T/Circuit.lean` | The circuit, with a table of `2 ^ (c + 1)` entries. | definition |
| `Tab.secondAddress_zero` | `T/Debraize.lean` | For the secret `0`, the address of the second lookup (without the carry) can be `0`. | proved |
| `Tab.secondAddress_ne_zero` | `T/Debraize.lean` | For the secret `2 ^ c`, this address is never `0`. | proved |
| **`debraizeA2B_not_isProbingSecure`** | `T/Debraize.lean` | **The method is not first-order probing secure, for all `c ≥ 1` and `n ≥ 2`.** | proved |
| `debraizeA2B_implements` | `T/DebraizeCorrect.lean` | The method is a correct conversion for `c ≥ 1` and `n ≥ 2`. Thus the flaw is a flaw of the masks only. | proved |
| `debraizeA2B_buildOk`, `debraizeA2B_size` | `T/DebraizeCorrect.lean` | No builder error. The cost is `6 * 2 ^ (c + 1) + 17 * n + 9` gates, for `c ≥ 1` and `n ≥ 2`. | proved |
| Instances for `(c, n)` = (1,2) and (4,8) | `MT/TableA2B/Instances.lean` | The negative theorem for 2 bits and for 32 bits. | proved |
| `#guard` checks | `MT/TableA2B/Eval.lean` | Correct for (1,2) and (1,3). The wires that leak are 56, 58, 59, 61 for (1,2), and 8 wires for (1,3). | evaluated |

**The reason for the flaw.** All chunks have the same mask `r`. The conversion subtracts
`r ‖ … ‖ r` in one operation. A borrow goes from the first chunk to the second chunk. The address of
the second lookup is `x₁ - r - [x₀ < r]`, and `r + [x₀ < r]` is not uniform. For the secret `0` the
address is `0` for `r = 0` and for `r = 2 ^ c - 1`. For the secret `2 ^ c` the address is never `0`.

## Not done and open points

* **The circuit `ksA2B` was not compared with the FSE 2015 paper.** A person with the paper must
  compare the sequence of the gates in `KS/Circuit.lean` with Algorithm 5 of the paper. The theorems
  are about the circuit in the file.
* `debraizeA2B c 1` is not a correct conversion (evaluated for `c = 1`). The address of the table has
  `c + 1` bits, and a word with one chunk has `c` bits. This limit comes from the model with one word
  size. It does not come from the source.
* The original table of Coron and Tchulkine, before the correction, was not examined.
* The algorithms of VB21 that correct the method of Debraize were not formalised.
* There are no theorems for higher orders, for glitches, or for transitions between registers.
* The cost counts a lookup as one gate and each constant as one gate. These counts are not cycle
  counts.
* This work makes no claim of priority. It did not include a systematic search for earlier formal
  proofs of these results.

## Sources

Labels: V = full text read (or the stated part), A = abstract only, S = search result only,
M = memory, D = own derivation.

| Source | Label | Use |
|---|---|---|
| M. Van Beirendonck, J.-P. D'Anvers, I. Verbauwhede, *Analysis and Comparison of Table-based Arithmetic to Boolean Masking*, TCHES 2021. <https://lirias.kuleuven.be/retrieve/3e1d0d8d-442f-4651-b3d5-8b14078b0bf5> | V (pages 1 to 14) | Algorithms 3 and 4 (`ctA2B`), Algorithms 5 and 6 (`debraizeA2B`), Section 4.2 (the flaw). |
| B. Jungk, R. Petri, M. Stöttinger, *Efficient Side-Channel Protections of ARX Ciphers*, TCHES 2018. <https://d-nb.info/1205123903/34> | V (PDF pages 3 to 10 and 20 to 27) | The Kogge-Stone recursion and the number of steps. |
| J.-S. Coron, J. Großschädl, M. Tibouchi, P. K. Vadnala, *Conversion from Arithmetic to Boolean Masking with Logarithmic Complexity*, FSE 2015 (ePrint 2014/891) | S and M | The structure and the operation counts of the subcircuits (4, 8, 2, and 28 for each step) agree with search results. The gate sequence comes from memory and from own work. The full text could not be opened: ePrint, Springer, ResearchGate, Semantic Scholar, CORE, and two servers of the University of Luxembourg refused the access or gave an error. |
| Coron and Tchulkine (CHES 2003), Debraize (CHES 2012) | not opened | Known only through VB21. |
| All proofs, the lookup model, the loop invariants, and the secrets `0` and `2 ^ c` in the negative proof | D | |

The differences between the circuits and the algorithms of VB21 are in the module documentation of
`T/Circuit.lean`.

## How to check

```
lake build Masking MaskingTest audit
lake exe audit
lake build MaskingTest.Gadgets.KoggeStone.Eval
lake build MaskingTest.Gadgets.TableA2B.Eval
lake build MaskingTest.Gadgets.TableA2B.Instances
```

Each of the three test modules needs about 4 seconds or less. Each of the 15 new modules of
`Masking` needs about 3 seconds or less. `MaskingTest.lean` does not import the test modules, because
that file is not in the file ownership of this task. Thus they must be built by name.

## Deviations from the rules

No theorem, no axiom, and no option deviates from the rules. There is no `maxHeartbeats` and no
`maxRecDepth`. These points are about the commands:

* Some calls had more than one command: pipes to `grep`, `head`, and `tail`, the prefix `time`, and
  one call with `;`.
* A `curl` call and a `sed` call were refused. They were not repeated.
* A Lean program in `.scratch/` added doc comments to the new modules of this task. It changed no
  other file.
* One build of `T/Debraize.lean` did not end in 10 minutes and was stopped. The proof was changed.
  The module now builds in less than 2 seconds.
* Two short builds were requested in one step. It is not known if they ran at the same time.
