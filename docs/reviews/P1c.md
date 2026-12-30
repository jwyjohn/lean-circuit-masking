# Review of the third pass on PINI conversion limits

## Verdict

**Accept with corrections.** The five-gate proofs cover the full word signature. The three-share circuit minima and the four-share gadget minima have the claimed witnesses. All five rows of the random word table agree with the circuits. The independence claim about the carry sharings is false. Several statements need explicit security or tape hypotheses. A new kernel check shows that the correct 1-PINI circuit `fifteen` needs exactly two Boolean questions per arithmetic bit in the worst case.

## Goal

Review commit `b083f6a` in the merged tree at `ad5f6e4`. Compare the third pass of `docs/directions/P1.md` with the declarations in `Masking/Explore/PINILimits/` and the evidence in `MaskingTest/Explore/PINILimits/`. Review tests below are in `MaskingTest/Review/P1c/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `OverflowModel.lean` 66, `layers`. See also `Packing.lean` 10 and 110, `base` | On zero Boolean input the low sharing is all zero for one of the four first tapes. Exactly on that event the XOR of the majority sharing is zero. On the other three tapes it is 8, the representation of one. The joint event has probability 1/4 and the product of the marginal probabilities is 1/16. See `layers_depend` in the review test `Bounds.lean`. | “The three preliminary layers use independent tapes. Both middle layers use the state of the first layer.” In `Packing` use “four layers with independent tapes”. |
| Misleading | `P1.md` 463 to 464, 540 to 587, `ArithmeticSearch.find` and `search` | Without security, two binary gates give the decoded word and zero by self-XOR. The lower bounds use 1-PINI. The two masks are gates one and five of `oneWordB2ABody` in the opposite order. Moving them is a paper argument. | “For well-formed correct two-share 1-PINI circuits with binary XOR, addition and subtraction at width at least three, the lower bound is six gates in both directions. For B2A with one word and the specified two initial XORs the minimum is seven. Both lower bounds use width-three evaluation and paper reductions.” Cite `goubinB2AOneRandBody` in `Security/MixedPINI/OneRand.lean` 80 to 92 for the exact prefix and its proved seven-gate upper bound. |
| Misleading | `P1.md` 481 to 482, 776, 785 to 786 and 825 to 828. `Binary.lean` 140 and `Twelve.lean` 218, both `isLeast_card` results | The earlier table specifies the class at lines 34 to 36. The third-pass rows omit it. Both minimizing witnesses expose outputs only. A width-three circuit has `8 ^ m` tapes for m declared words. No m gives 16. | “Over correct 2-PINI gadgets with four three-bit shares, finite nonempty randomness and decidable wire equality in universe zero, the least tape sizes are eight for A2B and sixteen for B2A. Both witnesses have output wires only. Attainment of eight by a word circuit is not proved here. Sixteen is impossible as a whole-word tape size.” |
| Misleading | `P1.md` 486, 788 to 794. `Twelve.lean` 242 and 273, `cube_le_card_sq_of_isPINI_b2a`, `two_le_randCount_of_isPINI_b2a_four` | The cube inequality uses `Nonempty R`. With an empty tape, correctness and PINI hold vacuously and the bound at width one would read `1 ≤ 0`. The review checks this in the kernel. No output layout condition is needed for the word corollary. | “For correct four-share 2-PINI B2A with finite nonempty tape, at positive width k the tape size R satisfies `(2 ^ (k-1)) ^ 3 ≤ R ^ 2`. At `k ≥ 3` such a word circuit needs at least two random words.” |
| Weak | `P1.md` 614 to 630 and 818 to 820, `HasRowBudget` | The conditional scope is clear. The open implication for budget one now has a counterexample. The original test `Rows.lean` checks a size difference and the high bit of addition only. | “`fast` and `reuse` satisfy the condition at all widths. The 1-PINI circuit `fifteen` satisfies `HasRowBudget fifteen B` exactly for `2 ≤ B`.” Cite the review test `Rows.lean`. |
| Weak | `P1.md` 470 and 477. Tests `WordCounts.lean` 13 to 16, `FourthBit.lean` 69 and `ArithmeticSearch.lean` 101 to 111 | Twenty endpoint tuples are printed. Two have equality guards. Elimination prints its tuple. A valid new hit also makes `search` succeed. | “Print 20 endpoint tuples and assert the two at (3,4) and (4,32). Check the group size condition for all stated parameters. Read the rank, conflict count and absence of search hits from evaluation output.” |
| Cosmetic | `ThreeBits.lean` 28 to 41, `Late.lean` 36 to 44, `Four.lean` 52 to 57 and 146. `OverflowTrace.lean` 197, `port` | The low-width restriction arguments recur at two target widths. The proof of `port` repeats the kernel computation of `cycleFour_size`. | Share restriction lemmas with target width `w ≤ k`. Put `cycleFour_size` beside `cycleFour_randCount` and use it in `port`. |

### Checked and found correct

* `A2BCircuit k` has one input and one output sharing, each with two shares. `WellFormed` checks output selections. Layouts may repeat or omit sources. The minima use decoded identity on every input and tape, 1-PINI and gate count. `Complete` and a bound on the number of random ports are absent.
* `gate_step` treats constants, complement, negation, both shifts, XOR, AND, OR, addition and subtraction. `raw_input`, `safe_trace` and `pool_of_trace` cover the actual layout and program. `Pool.pad` copies functions in the proof. It charges no fictitious circuit operation. `Pool.exclude_four` covers outputs before the last gate, either order of the last output, and coincident outputs.
* `first_two` splits into a simple wire and the two orientations of a mask. `ready_binary` handles a deterministic side, including a transformed column. `blocked_change` and `chain_two` only need surjectivity at each input to preserve supports. `both_blocked` covers copies, constants, unary gates, positive shifts by failure of surjectivity, and binary gates. The proof uses the single-wire part of 1-PINI. The same support argument needs only first-order NI, a derivation on paper here.
* `no_rows` projects the two decoding equations after fixing the row tape. Earlier right shifts are allowed. `shared_low` and `no_final` transfer the parallel case by Lean lemmas. `ThreeBits.no_rows` and the twelve parts of `Parallel.impossible` use kernel reduction. There are `2 * 6^4 * 3 * 11 * 4 = 342144` parallel choices. The eleven constant-tape assignments and the shared or distinct port tests are necessary conditions. The compiled `Shapes` checks are separate. In `single`, the second input row uses `z XOR 1` even for addition. The kernel proof chooses the successor in the input group.
* The two `five_le_size` theorems and their minimum versions require `3 ≤ k`. Both four-gate witnesses at width two preclude dropping this condition. Wiring costs zero for `k ≤ 1`. The seven-gate B2A and refreshed A2B witnesses make both minima finite. `gate_intervals_five` uses `Reuse.gates k + 2` for A2B. The width-four endpoint is 25. At width three `fifteen_isPINIA2B` and `fifteen_cost` give 15 gates and one word. The 18-entry table includes the three inputs and agrees with the builder. The output positions are 16 and 17.
* `IsSecureA2B` uses first-order probing security on additive input sharings. `refresh_secure_a2b_isSNI` uses a uniform arithmetic refresh before the conversion. The tape equivalence and wire map transfer the simulations. Extra ports for declared randomness are simulated directly. `exists_pini_of_secure_a2b` proves valid outputs, decoded identity, 1-PINI and exact increments of two gates and one word. `piniA2BGateComplexity_le_add_two` uses attainment. The converse inequality follows from input privacy. `a2bConstantCostQuestion_iff_pini` concerns a uniform numerical bound with possibly different circuits at each width.

### Arithmetic rows

`RowBudget` chooses one question set for each arithmetic gate and bit, valid for all values of the second share b. `HasRowBudget` chooses a single tape function of b for the whole trace. Neither width inequality requires security or valid output selections. For a correct circuit, A arithmetic operations and S shifts give `k ≤ (1 + B*A) * 2^S`. The logarithmic bound follows at B = 1. At widths zero and one its left side is zero.

The review test `Rows.lean` proves `budget_of_no_arithmetic` by induction. It applies to `fast` and `reuse` for all k and to the 1-PINI circuit `goubinA2BOneRand 3`. Compiled counts at widths 0, 1, 2, 3, 4, 8 and 32 are zero for both Goubin variants, `ksA2B`, `evenA2B`, `fast`, `reuse`, `cgvA2B`, `ksCgvA2B`, `recA2B`, `xorRecA2B` and the dense, sparse and output-refreshed two-share recursive A2B circuits. For `logA2B` the count is two. The two arithmetic gates of the initial refresh reduce to the separate inputs on the zero tape. The kernel proof `budget_refresh` covers `logA2B 3` and the refreshed `reuse` at every width.

The four-gate `a2bTwoBit.circuit 2` also satisfies budget one by kernel proof. On the zero tape its addition returns a. The difference `(b XOR a) - a` modulo four depends on a only through its low bit.

In `fifteenBody` wire 11 is the second addition. At b = 2 and 3 its bit at position two distinguishes all four low two-bit values of a, for all choices of the two tape values. One Boolean question gives at most two answer patterns. On the zero tape, the first addition needs one question per bit and the second needs only the two low bits of a. `fifteen_budget_iff` proves both directions on the actual program. The question sets can vary with the gate and the bit.

### Tapes and circuit words

* `Fourth.impossible` quantifies over a table function at all triples of two-bit inputs and all independent lower correction choices. Its certificate XORs equations to one. The fourth-bit obstruction applies to these adjacent views only. `cycleFour` carries a separate majority bit. At arithmetic input (3,3,3) the middle carry is two. Its high bit contributes to the last correction.
* `Packing.Data.valid` covers two raw observations, mixed raw and internal observations, output requests and ordinary cells. `physical` is a bijection. The first word supplies the first and last layers. The second supplies the two middle layers. The kernel checks the 205 gate equations, output gates 194, 199 and 204, and decoding for both directions. The two `isLeast_randCount` sets require well-formed correct three-share order-two circuits of width four. The full-order divisor is 64. One word gives only 16 tapes. Each witness uses two words.
* At four shares, `PairLaw.b2a_width` proves the individual divisibility and the parity law of the pair sum at zero input. `PairLaw.a2b` uses the pair XOR at width three. A pair and its complement both fit order two. The tape count is a multiple of four. The two-value exclusions remove four A2B tapes and at most eight B2A tapes. `not_twelve` excludes the remaining positive multiple below sixteen. `eightA2B n` uses `n+4` shares. Its first four even masks cancel and extra positions retain their input. `match_pair` permits a joint translation for at most two observed positions. `evenMaskB2AAt` uses two even words. Projecting a gadget to its outputs preserves the relevant PINI budget. The minima thus answer a question about what input and output laws alone force.
* The cube proof compares the size of a parity class with the product of two marginal support bounds. The conclusion also holds at k = 0 by nonemptiness. The width-three word result needs the exact sixteen-tape minimum since the cube test permits eight. At greater widths the cube suffices.
* `blocks_dvd_card_of_isPINI_b2a` and `blocks_dvd_card_of_isPINI_a2b` require `t < n` and `(m+1)*(n-t) ≤ n`. Neither needs positive width or an inhabited tape. Divisibility is automatic on an empty tape, for k at most one, or for m = 0. At t = 0 only m = 0 fits. At n = 0 there is no such t. At n = 1 the only choice is t = m = 0. The two-share `evenMaskB2A 1 2` has two tapes. With m = 2, dropping the first premise at t = 2 or the second at t = 1 would require four to divide two.
* `blocks_le_randCount_of_isPINI` needs positive width for rounding and no layout assumption. At k = 0, n = 1 and m = 0 the two sides of `word_rounding` differ. The two interval theorems use n+1 shares and order n. They prove existence of a least attainable word count. For n = 0 one share suffices with zero randomness. For k = 1 the lower endpoint is zero. The upper endpoints use just the named families. They omit the specialized three-share circuits and the later direct recursions.

### Cost evidence

`Bounds.lean` takes `randCount` from each of the four B2A and three A2B circuits. It changes the order of the comparisons and checks the two differences as well. Each row agrees with `P1.md` 727 to 731.

| Shares | Width | Lower | B2A upper | B2A gap | A2B upper | A2B gap | Review evidence |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | 4 | 2 | 7 | 5 | 28 | 26 | Evaluation |
| 3 | 32 | 2 | 7 | 5 | 64 | 62 | Evaluation |
| 4 | 32 | 3 | 18 | 15 | 128 | 125 | Evaluation |
| 8 | 32 | 7 | 374 | 367 | 704 | 697 | Kernel |
| 16 | 32 | 15 | 5248 | 5233 | 3328 | 3313 | Kernel |

The review guards also count both `cycleFour` programs, `fifteen` and `reuse 4`. I found no discrepancy with the coordinator's circuit checks. The original `Overflow` guards test the 4096 column triples, 64 binary tuples and all 256 physical tapes on input (3,3,3) per direction. The pair histogram concerns outputs zero and one on that input. The original `Pairs` guards test the mask translations, both support exclusions, the parity constraint at twelve and the numerical cube comparison through width 32. The original `SmallUpper` guards test the builder, decoded correctness and first-order PINI.

### Search evidence

I reran `ArithmeticFive`, `ArithmeticMore` and `ArithmeticSix`. The first two returned no match in either direction at width three with five gates and respectively one, two and three random words. The third returned no match for six B2A gates with one word and prefix `a XOR r, b XOR r`. I also reran `FourthBit`. It printed 1024, 714, 48 and the certificate used by `Fourth.lean`. These results are compiled evaluations.

Both guards in `Shapes` returned zero hits on rerun. At width three `single` uses both directions, eight starting values and the six operations XOR, AND, OR, addition and both subtraction orders. It quantifies over row values and a common value per column. The parallel test `both` uses the same six choices at each gate. Its last gate can also take zero or all ones as one operand. There is no fixed random word count here. It tests equal values on every port and either a shared mask port or distinct mask ports with the first set to one and the second to zero. These are necessary conditions on four-gate shapes.

The width-two guards in `ArithmeticSearch` expect hits with four gates and one word. `binary` uses unordered XOR and addition, both orders for distinct operands of subtraction, and self-XOR for zero. `visit` requires local wire distributions, compatible output roles, a correct partner and references to all live values. At bit zero all three operations give XOR. Mask 3 violates locality. Each solution in the stated class can order ready gates by the larger and then smaller argument after its prefix. A new eligible gate uses the newest identifier.

**D, paper reduction.** Low-three-bit projection preserves all three operations and gives equally many extensions of each tape. A removable gate contradicts the lower bound for the shorter length. A single occurrence of a random input in a gate permits a permutation of that input. A lone occurrence as output contradicts correctness. Hence five gates give twelve slots for five gates, two shares and two references per used random word. Three words cannot fit. With two words, bit-zero parity forces the one duplicate to be a gate with only random ancestors. A random-only gate can go first. This explains the forced first step at two words. The six-gate search fixes both first gates. The reductions do not extend the search conclusion to shifts, constants, bitwise AND or OR, or arbitrary six-gate prefixes.

### Standards and proof hygiene

`Carry`, `Condition`, `Gates`, `Late`, `RandomSpace` and the five older `Search*` tests have comment edits only. `Four` also imports `Parallel`, adds private definitions and proof helpers, and appends the two public lower bounds. The addition is more than comment and lemma text. The new names consistently use the direction namespace. The finite checks in `Parallel` split the work into 28,512 choices per declaration. The metaprograms in `SmallUpper` and `OverflowTrace` submit reflexivity proofs to the kernel. The cost check for the output ports is separate from the trace equations. `Overflow.local_last` and `PairLaw.not_twelve` have only local uses in this tree.

A single-worker profile of `Parallel.lean` reported 129 seconds of cumulative type checking. The visible individual checks included times from 9.18 to 13 seconds. I saw no evidence that any one declaration approaches the ten-minute evaluation limit. These timings depend on machine load.

### Comparisons with earlier work

These comparisons use only project material. The source labels of the research notes apply to their descriptions of papers.

* Earlier local conversion bounds use different measures. `minCost_andCount_a2b` gives exactly `k - 1` binary ANDs for correct two-input-share A2B with positive output share count. `one_le_andCount_of_b2a` gives at least one AND under first-order bit probing security at width at least two with positive input share count and at most five output shares. Note 02 §5 gives the degree and mixed-difference arguments for bit gates. For word gates, `three_le_size_of_isSecureA2B` gives three at width at least two under first-order probing security. `A2BCostAlt.shift_lower_bound` gives `k ≤ 2^S` without arithmetic gates. The new row bound extends this last statement to a controlled set of arithmetic operations.
* Note 02, software rows 1, 2 and 9, and note 04 §5 give Goubin's first-order B2A with one word and seven operations (five XOR and two subtractions), A2B with one word and `5*k+5` operations for positive width, and the logarithmic Kogge and Stone A2B of Coron, Großschädl, Tibouchi and Vadnala. The notes give weaker evidence for the three-word count of the last construction. In the library the original Goubin circuits and `ksA2B` fail NI at `k ≥ 2`. The one-word variants in `MixedPINI` have 1-SNI. The earlier uniform refresh theorem supplies the semantic step. This pass proves the exact overhead for arbitrary layouts and compares nonuniform gate minima. I found no matching statement of the full-basis lower bound, restricted searches, fifteen-gate witness or row criterion in the notes.
* Note 02, rows 6, 8, 10 to 13 and 21, covers second-order tables of Vadnala and Großschädl, the CGV14 constructions, Hutter and Tunstall's reported second-order B2A (31 instructions and five words, limited proof evidence), the general SNI conversions of Coron and of Bettale, Coron and Zeitoun, and bitsliced PINI by Bronchain and Cassiers. Note 03 §3.2 attributes PINI composition to Cassiers and Standaert. I found no corresponding four-bit, three-share word minimum, adjacent-view exclusion or physical packing certificate in those accounts.
* Note 04 §§1.1, 1.2 and 1.5 reports the binary private multiplication bounds of Belaïd et al. in the compression model, d random bits at `d ≥ 2` and d+1 at `d ≥ 3`. The finite-field NI comparison reports `⌈d/2⌉` under an algebraic condition. The observable-randomness product proof and the full-order SNI refresh argument in §2.2 are project derivations. These concern different gadgets and budgets. The earlier local full-order PINI divisor underlies the word intervals. Notes 02 §7 and 04 §5 report that the search of this project found no earlier published conversion lower bound for randomness, gates or depth. I found no matching pair law, cube bound, eight- or sixteen-tape minimum, or grouped divisor there.

## Improvements

1. Use the exact row budget of `fifteen` to state the limit of the width argument. A result for a circuit family needs an explicit budget independent of width.
2. Give the binary search a kernel-checked coverage theorem or certificate. Include the live references, key ordering, fixed prefixes, low-bit projection and tape permutations.
3. Extend the word interval tables with the specialized witnesses and the direct recursion costs. Retain the separate columns for arbitrary gadget tape sizes and whole-word circuit costs.

## Not examined

I did not rerun the earlier full-signature searches, repeat the coordinator's mechanical checks, inspect unpublished work or open external papers.

## Not done and open points

**Not proved** here are the binary search coverage theorem, exact unrestricted gate minima for widths at least three, an unconditional growing A2B bound, attainment by a circuit of the eight-tape A2B gadget minimum and general intermediate-order minima. The review concerns the specified commit.

## Sources

* V. Project `README.md`, `docs/research/README.md`, `docs/proofs/REPORT.md`, the third pass of `docs/directions/P1.md`, the new review tests, and the cited declarations and test definitions.
* D. The row proofs, layer dependence, parameter checks, cost comparisons and paper coverage analysis. The literature comparisons use the local accounts in research notes 02 §§2 and 5 to 8, 03 §3.2 and 04 §§1, 2.2 and 5. No primary paper has label V in this review.
* M. No literature statement from memory.

## How to check

Run each command separately.

```sh
timeout 110 lake build MaskingTest.Review.P1c.Rows
timeout 110 lake build MaskingTest.Review.P1c.Bounds
timeout 120 lake env lean MaskingTest/Explore/PINILimits/ArithmeticFive.lean
timeout 120 lake env lean MaskingTest/Explore/PINILimits/ArithmeticMore.lean
timeout 130 lake env lean MaskingTest/Explore/PINILimits/ArithmeticSix.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/Shapes.lean
timeout 40 lake env lean MaskingTest/Explore/PINILimits/FourthBit.lean
timeout 180 lake env lean -j1 --profile Masking/Explore/PINILimits/Parallel.lean
```

## Deviations from the rules

None.
