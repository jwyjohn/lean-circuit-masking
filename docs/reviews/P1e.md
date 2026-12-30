# Fifth review of the PINI conversion limits

## Verdict

**Accept with corrections.** The gate bounds hold over the full word signature with the stated hypotheses. I found no false main theorem or incorrect numerical endpoint. The kernel also checks that correctness and full PINI imply valid outputs at positive width. Several comments omit conditions on correctness, width, support or counts. The intervals use named families for the upper endpoints.

## Goal

Check the fifth pass through `d7894be` in the merged sources at `1118db5`. Library file names below refer to `Masking/Explore/PINILimits/` unless qualified. Report lines refer to `docs/directions/P1.md`. The independent proofs and guards are in `MaskingTest/Review/P1e/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | `ShareGates.lean` 83 to 168, `PortCount.uniform`, `strong` and the gate bound comments | In `Ports.lean`, `repeatZero` has constant outputs, order-one SNI and no live words. At width two `repeatWord` has valid outputs, order-one SNI and PINI and zero gates. Both identity conversions fail. Identity wiring at width one is PINI with zero gates. | “For a correct identity conversion at positive width, with surjective input decoder and output decoder fixing a missing share, full SNI forces at least n live words. If both decoders fix a missing share, the circuit needs at least 2n binary gates.” For the PINI corollaries say “A correct full-order PINI conversion at width at least two needs at least n + (n − n/k) binary gates.” |
| Misleading | `OneCount.lean` 151 to 155, `balanced_iff_reaches`. `TailCounts.lean` 163 to 178, `total_words` and `more_words_iff` | `Scope.lean` checks a correct two-bit A2B with one random word. Let y be r AND (r shifted right by one). Return ((a+b) XOR y, y). The kernel gives counts 3, 1 and 0 at words 0, 1 and 2. Both 0 and 1 occur. The two table entries sum to 4 and one exceeds 2. PINI fails. | “Assume positive width and equal counts within each parity class of the zero-input tail. With one tail position and exactly 2^k tapes, balance is equivalent to reaching 0 and 1. With n tail positions and n random words the entries sum to 2^n. For n < k, an entry above 2^n is equivalent to at least n+1 declared words.” |
| Misleading | `TailCounts.lean` 203, `three_le_of_five` | `Scope.lean` checks `sumOnly` at width three. It returns the sum and two zeros. All eight tapes of one declared word agree on the tail. It is correct and fails order-two PINI. | “For a correct three-share 2-PINI A2B or B2A at width at least three, five distinct tapes with equal tails at one input force at least three declared words.” |
| Misleading | `Six.lean` 11, 109, 119. `Seven.lean` 11, 76, 85, 90. `LowTrace.lean` 26 to 39 and `LowBasis.lean` 190 to 199, six-gate corollaries | Both four-gate width-two circuits use only XOR, addition and subtraction. `Scope.lean` proves `XorMasks bitMasks` and size two. At width one the two XOR masks themselves are valid outputs. Compiled checks accept both directions and both security notions. | “At width at least three a well-formed correct two-share 1-PINI conversion needs at least six gates in the indicated basis. In XorMasks it needs at least seven. B2A attains seven there.” |
| Misleading | `Diagonal.lean` 13 to 16, 302, `cancel_pair` argument and `five_of_masks`. `LowTrace.lean` 226, `LowTrace.bounded` | `FivePorts.mix` carries both share coefficients and both tape coefficients. Cancellation uses the restricted slot multiset. From the raw ports, a+b and a XOR a already decode A2B. This misses `Good`. The bounded reduction would contradict `six_le` for such a two-gate program. | “For the seven slots of `cancel_pair`, one tape coefficient occurs only at gates without share coefficients. From the projected mask pool every decoding continuation satisfying `Good` at each gate costs at least five gates. A correct two-share 1-PINI conversion with a low trace, width at least three and size at most g gives a support program with budget g and g/2 tape words.” |
| Misleading | `Rows.lean` 349 and 415, `width_le_bitwise_of_budget`, `width_le_of_gate_limit`. `RowCount.lean` 11 to 14 and `many_rows_of_gate_limit` | One arithmetic leaf can have several rows. `Scope.lean` checks four distinct rows for the high bit of a+b at width two. A wire-only circuit has no arithmetic bits at any width. Even a correct one-bit wiring has none. | “Each arithmetic leaf needs at most B Boolean questions for its bit. Each raw input leaf needs at most one. For a correct two-share A2B of size at most g with k > max(1,B)·2^⌊(g+1)/2⌋, each permitted tape function gives some arithmetic bit with more than 2^B rows.” |
| Weak | Report 1392 to 1402, `PortCount.lean` 10 to 15, `colors` | A constant has empty support. `one_bit` uses `base`. A binary gate inherits its first argument's label even when that argument is constant. A used random word can also cancel, as in r XOR r. | “Each wire has a representative source label. Constants use the base label. Each binary gate records the XOR of its two argument labels' colors. The live set counts syntactic reachability from the outputs.” |
| Weak | Report 1435 to 1452, `GateIntervals.lean` 34 to 44 | The report correctly names the families and leaves optimality open. At two shares and width eight, A2B costs 41 with `shiftSeed`, below both family endpoints 76 and 78. B2A costs 7 against 10. | “These upper endpoints minimize the named families. The specialized two-share circuits can improve all four upper endpoints.” |
| Cosmetic | `Connected.lean` 109 to 115, `all_inputs`. `ParityFlow.lean` 127, `par_one` | The final contradiction in `all_inputs` reconstructs `Masking.one_ne_zero_bitVec`. The parity lemma has clients in the cancellation proof and `OneCount`. | Use `exact one_ne_zero_bitVec hk bad` for the contradiction after importing the declaration if necessary. Keep the parity lemma available to its clients. |

### Checked and found correct

* `UnaryCircuit n k` uses one sharing in and one out, each with s = n+1 shares. `binary` counts XOR, AND, OR, addition and subtraction. `size` counts these, constants, complement, negation and both shifts, including dead gates. Output selection and aliases cost zero. All program wires and the default wire are observable. No completeness premise limits the layouts.
* `fanIn` bounds a common set of program input positions for all gate supports by twice the size. `colors` gives a representative and a code with one bit per binary gate. Equal codes make agreement at a wire's representative equivalent to agreement on each member of its support. Repeated source labels count once in `live`.
* `Varies` changes one tail coordinate from the zero-tape output at zero input, keeping every other tail coordinate fixed. Position zero may compensate. In `connected`, matching codes and the color at output zero let the proof splice the two tapes. A separated coordinate would be the only changed output. `FixesShare O` excludes this. `FixesShare I` forces every input share to matter. This gives n plus the live cardinality as a binary gate lower bound.
* `parity` uses `EvenInvariant` at zero. The parity class of the zero-tape tail contains `(2^(k-1))^n` tuples. Each coordinate can change when k ≥ 2. `uniform` gets all `(2^k)^n` tuples at positive width. Restricting the tape to the live coordinates preserves the output. The resulting lower bounds are `n + (n - n/k)` and `2*n`. Both directions use the same rounding. `PrefixTape.gates` separately restricts the tape to gate input supports. A direct random input outside these supports becomes zero on both sides of a match. For k ≥ 2 and jointly matched decoded prefixes it gives `p - p/k ≤ 2*c.size` and `n*(n+1) ≤ 8*c.size` with p = n(n+1)/2. It requires neither PINI nor valid output selections.

### Necessary hypotheses and intervals

**Kernel proofs in Ports.lean.** `valid` proves `c.WellFormed` from positive width, `FixesShare I`, identity correctness and order-n PINI, for arbitrary O. Change input j from zero to one. Simulate all other outputs together by `simulatable_outputs_of_isPINI`. If output j were missing it would be constant, so the two different secrets would have identical output tuples. Consequently no smaller circuit can arise by removing the valid-output premise. `surjective` varies share zero. A finite injective self-map of the words is surjective. `strong` thus removes both the surjectivity and valid-output premises of `PortCount.strong`. The addition and XOR decoder lemmas give both properties for every n and k here, including one share and width zero.

**Compiled controls in Ports.lean.** For s = 3 and k = 3, folding the inputs with two additions or two XORs and generating a shared zero by self-XOR takes three gates. The outputs are the fold and two copies of zero. Both circuits have valid outputs, the required correctness and order-zero PINI. The full-order lower bound is four. This shows why some security hypothesis is essential. Necessity of every last probe in the order for larger share counts is **not proved**. At width one the identity costs zero against the PINI expression one for n = 1. At width zero it costs zero against the SNI expression two. The correctness control is `repeatWord` above.

`gateCosts` ranges over sizes of all well-formed identity conversions with the chosen decoders, order n and SNI for true or PINI for false. The four interval results supply actual least elements of these sets. `Price.WithPair` gives the minimum of CGV and sparse A2B gate counts. `Price.StrongWithPair` gives the minimum of CGV and refreshed sparse A2B. `Price.DirectB` gives the minimum of direct B2A and `min (bczGates s) (coronGates s) + 1` for both notions. Gate and tape witnesses may differ.

For n = 0, the order is zero and one share needs no gates. Both bounds are attained. For n = 1, the positive-width SNI expression is two and is attained at width one by the two masks. For k ≥ 2 both lower bounds are two. At width two the actual minima are four. Above width two the earlier unrestricted lower bound is five. No nontrivial attainment of the PINI bound is established here.

| Shares s | k | PINI lower | SNI lower | A2B upper PINI | A2B upper SNI | B2A upper both | Other checked witnesses |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 2 | 0 | 0 | 0 | 0 | 0 | wiring |
| 2 | 2 | 2 | 2 | 28 | 29 | 10 | 4 in each case |
| 2 | 3 | 2 | 2 | 28 | 30 | 10 | A2B 13 and 15, B2A 7 |
| 2 | 4 | 2 | 2 | 52 | 53 | 10 | A2B 21, B2A 7 |
| 2 | 8 | 2 | 2 | 76 | 78 | 10 | A2B 41, B2A 7 |
| 2 | 32 | 2 | 2 | 124 | 126 | 10 | refreshed reuse 80, B2A 7 |
| 3 | 2 | 3 | 4 | 91 | 97 | 36 | PINI `cycleTwo` 22 |
| 3 | 8 | 4 | 4 | 253 | 259 | 36 | |
| 4 | 32 | 6 | 6 | 775 | 787 | 90 | |
| 8 | 32 | 14 | 14 | 3723 | 3779 | 1830 | |

`Scope.lean` checks the three family endpoints by evaluation. At n ≥ 1, k ≥ 1 and n ≤ l ≤ 2n, `gate_ratios` uses p = l·n·ksRounds k and q = min(cap,p). Together with `a2b_endpoints` and `b2a_endpoints` it gives p/2 ≤ A ≤ A′ ≤ 60p and q/2 ≤ B ≤ 108q over the reals. The ratios in the report follow by division. The PINI interval itself starts at width two. These factors concern the chosen endpoints.

### Restricted bases and finite proofs

* `outsideBinary` accepts XOR, addition and subtraction when its result is false. `BinaryWord` adds exactly one declared random word. `XorMasks` requires distinct gates computing a XOR r and b XOR r on every input and tape. Gate order and reachability from outputs are free. `goubinB2AOneRand` and `oneWordB2A` satisfy this condition and 1-SNI. The original Goubin B2A also has the two values but fails NI from width two. `goubinSNI` uses the binary basis with two words. The three-bit `P1d.binaryA2B` supplies a 15-gate 1-PINI A2B witness. The review instantiates `XorMasks.low` on it.
* `outsideLow` adds constants divisible by eight, left shifts except by two, and right shifts by zero or at least k. AND, OR, complement and negation remain outside. `Scope.lean` checks that `thirteen`, `strongThree`, `shiftSeed 3` and `evenB2A 3` each have an excluded operation. Membership in the semantic trace class requires a separate argument.
* `LowTrace` gives a surjective tape map, a view per gate recovered from its actual value, copies or one permitted binary step per gate, and exact low output words available from the pool. A projected function can differ from literal truncation. `of_basis` constructs ordinary truncations with a reindexing of the tape. `LowMasks` requires a trace with one projected word and two distinct projected mask gates. The physical tape length remains free. The two B2A minima are seven. `PINIJoined.IsSNIB2A` includes valid outputs, identity correctness and order-one SNI. There is no minimum theorem here for A2B in that class.
* `Uses.from_circuit` uses actual wire simulations to give `Good`, a choice of one input that can vary with a matching tape for each change. The model preserves support. It imposes no equality of multiplicities. `Net` records a decoding pair, duplication and binary steps. The initial multiset cardinality plus the copies equals the list length plus two. `twice` concerns coordinates occurring in the initial multiset of a shortest raw continuation. Inverting a gate eliminates a lone use. `Net.wordSlots` and `Can.compact` give the floor of half the gate budget.
* `Net.five` transfers a short list into the earlier four-step exclusion. In a putative five-step list with two used random words, `extra` leaves one even slot and `cancel_pair` controls cancellations. `six_le` uses separate arguments for at most one and at least two coordinates. Its diagonal projection preserves the required `Lanes.Good` tests. `Lanes.no_five` then applies. `LowTrace.run` lifts all three-bit inputs and tapes. Reserving the two mask indices lets `five_of_masks` exclude four more steps. All of these reductions, the six bounds for binary, semantic and extended bases and the two seven-gate bounds are kernel proofs. The separate `bounded` result gives a necessary finite support instance.

### Outputs, rows and prefixes

`BalancedAtZero` compares counts of words 0 and 1 at output index one on all-zero input. Both equivalences use positive width, a finite nonempty tape, decidable wire equality, correctness and 1-PINI. The table and surrounding text supply these qualifications. `thirteen_not_isSNI` separates the second output supports at (0,0) and (0,1). The two added XORs in `strongThree` preserve decoding. Each output separately permutes the tape. The measured costs 13 and 15 use one word each.

`ShiftSeed.tri` concerns the unshifted seed. The shifted word loses its top bit. `seed_low` gives agreement on j+1 low bits after j updates, and `done` gives the required shifted equality after k−2 updates. The builder, correctness, 1-SNI, all-order PINI and cost theorems cover k = 0 and 1. Widths 0, 1 and 2 all cost 11 gates and one word. At k ≥ 2 the cost is 5k+1. The endpoints 15 and 21 for SNI and 21 for four-bit PINI agree with the contracts.

`HasRowBudget` chooses one tape function of b for the entire program. The questions can depend on the gate and bit. The row is a function of b at fixed a. `rowBudget_iff_count` uses at most 2^B distinct rows at every arithmetic bit. Out-of-range bits are zero. With D = max(1,B), the two bounds are k ≤ D·2^(A+S) and k ≤ D·2^(P+1). The disjoint operation counts and the final decoder XOR give twice the ceiling logarithm of ⌈k/D⌉ at most size+1. This handles B = 0 and k = 0. The constant-cost implication chooses one g, then a 1-PINI circuit for every width. The arithmetic bit can depend on the tape function. The report preserves the threshold and question restriction.

`specialized_rows`, `general_rows`, `pair_rows` and `short_rows` in the joined results cover the one-word Goubin variant, even A2B, refreshed reuse, CGV, the recursive and pair trees and `twentyThree` at the stated widths. `two_questions_strict` uses `thirteen`. The review proofs `seed_rows` and `strong_rows` give budget one for `shiftSeed` at k ≥ 2 and minimum budget two for `strongThree`. The latter proof factors the builder through an arbitrary state. Each appended XOR preserves `RowBudget`.

`Fifth.no_quadratic` allows the low five bits of each operand, low four sum bits, column-one majority and one. On sixteen specified inputs all quadratic terms have even weight and the target has weight one. The theorem excludes decoded quadratic formulas over these sources. Additional intermediate functions and general two-word circuits remain open.

`TailCounts.multiplicity` fixes the entire tail. `table` uses zero or one in each position at zero input. `changes` takes the XOR of corresponding low bits. For positive width and correct full PINI, `a2b` and `b2a` transfer every multiplicity to that table. These identities even allow an empty finite tape. Under the parity law, `total` multiplies the sum by `(2^(k-1))^n` to recover the tape cardinality. All declared words count.

**Kernel proofs in Tails.lean.** At three shares and k ≥ 3, three declared words already supply more than four tapes per possible tail on average, at every fixed input. `five_of_three` embeds five indices in one fibre. `three_iff_five` combines this with `three_le_of_five` for correct 2-PINI conversions. The direct A2B and B2A trees satisfy the witness at every input. In both directions `cycleThree` and `cycleFour` have exactly two random words and never satisfy it. A proof of the witness from the other circuit properties alone at k ≥ 5 would settle the corresponding word bound.

### Evaluations and proof hygiene

Each original test passed under its own 80 second limit. Elapsed times in seconds include startup. `FanIn` 3.9 compares actual binary counts. `FivePorts` 5.6 checks costs and the diagonal example. `ThreeSuffix` 3.3 checks the five correctness searches over the stated chains, with only (3,3) for the plain selector succeeding. `ShiftSeed` 6.7 checks widths two through four. `StrongThree` 4.2 checks both decisions on `thirteen` and SNI on `strongThree`. `Scope.lean` checks PINI on the latter. `MoreRows` 3.2 uses a kernel example and evaluates the logarithm implication. `FifthCarry` 2.6 checks the 400 ordered products of the twenty sources other than the constant. `TailCounts` 5.1 compares all 256 bins on three inputs in both directions. `Checks` 8.6 contains five kernel instantiations and 27 guards as reported at line 1518. The five examples reuse theorems.

The earlier review's substantive changes appear in the carry identity, binary hypotheses, finite path tests, nonempty support bound and distinction between translations and independent sampling. The new short gate comments still need the width. I relied on the supplied declaration comparison. The review modules built individually in under ten seconds each with default limits on their final runs. The direct reductions in `Fifth.even_term` and `Thirteen.high_perm` range over finite products. I have no measured margin per declaration. The private helpers `bounds` in `GateIntervals.lean` and `interval` in `Words.lean` share a least-element argument with different lower premises. All uses of `Uses.pure_args` in the library occur in `Cancellation.lean`, so the lemma can be private. `PINILimits.available` occurs in public fields. No naming issue changes a contract.

### Earlier results

These references use the project's notes and their evidence labels. I opened no paper.

* Note 02 §2 and note 04 §5 give Goubin 2001 at seven B2A operations and 5k+5 A2B operations for positive width, each with one word. The evidence is indirect through later work and search results. The original circuits have first-order probing security in this library. The one-word variants have 1-SNI. The seven-gate result gives a converse restricted to the projected mask class. The shifted seed saves four gates for k ≥ 2. At width three the two short circuits use 13 and 15 against 20. Coron, Großschädl, Tibouchi and Vadnala 2015 use logarithmic first-order A2B and three words according to note 02, label S. The row lower bound requires an extra hypothesis. Table lookups in Coron and Tchulkine 2003 use another cost model.
* Note 04 §§1 and 2 gives the Belaïd et al. 2016 bounds for private binary compression, d bits for d ≥ 2 and d+1 for d ≥ 3. Its 2017 finite-field discussion has structural restrictions. The observable-randomness NI multiplication argument and the SNI refresh lower bound are project derivations. The local ring multiplication result requires d random elements. The output laws and live-word argument here concern identity conversions between distinct encodings.
* Note 04 §§3 and 6 reports the degree bound of Boyar and Peralta and the bit multiplication counts for addition. The local packed A2B bound charges k−1 bit ANDs. Word gates, mixed arithmetic rows and the fifth-bit source restriction use different units or function classes. Note 03 §1 gives the simulation budgets.
* The search of this project found no earlier matching result for the full-word binary gate bounds, restricted tape reduction and minima, short circuit contracts, parity-count characterization, row bounds, fifth-bit exclusion, joint prefix gate bound or tail criterion. The interval endpoints use existing constructions. This comparison supplies no priority evidence.

## Improvements

1. Derive valid outputs and input surjectivity once from the weaker hypotheses in `Ports.lean`. Give the two PINI and two SNI corollaries with the reduced premises.
2. Include the specialized two-share circuits and the three-share cycles among the endpoint witnesses. Record the width and gate basis at each minimum.
3. State the five-tape equivalence and the two new row contracts with the circuit results. Share the Boolean loop preservation lemma with `BooleanProgram`.

## Not examined

I did not repeat the coordinator's full build, declaration comparison or audit. I did not rerun the earlier packed proof reductions, measure individual heartbeat margins or consult external sources.

## Not done and open points

**Not proved** here are the unrestricted minima from width three, sharpness for more than two shares, the precise order needed for each gate bound, general attainment of the prefix bound, a fixed row budget for arbitrary arithmetic, and a two-word construction or exclusion at width five and above. I checked the named basis witnesses. I did not classify every semantic low trace in the library.

## Sources

* V. Project `README.md`, `docs/research/README.md`, `docs/proofs/REPORT.md`, the fifth-pass report section, the named original tests and review tests. I used the relevant Lean statements and proofs, the earlier review findings, and the encoding and circuit definitions.
* D. The implication proofs, checks, examples and scope comparisons here. The literature discussion uses local notes 02 §§2, 5, 7, 03 §1 and 04 §§1, 2, 3, 5, 6. The notes' labels apply to their own sources.
* M. No literature claim from memory.

## How to check

Run each command separately.

```sh
timeout 80 lake build MaskingTest.Review.P1e.Ports
timeout 80 lake build MaskingTest.Review.P1e.Tails
timeout 80 lake build MaskingTest.Review.P1e.Scope
timeout 80 lake env lean MaskingTest/Explore/PINILimits/FanIn.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/FivePorts.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/ThreeSuffix.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/ShiftSeed.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/StrongThree.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/MoreRows.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/FifthCarry.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/TailCounts.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/Checks.lean
```

## Deviations from the rules

None.
