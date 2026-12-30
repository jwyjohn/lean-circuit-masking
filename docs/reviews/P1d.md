# Fourth review of the PINI conversion limits

## Verdict

**Accept with corrections.** I found no false main Lean theorem or wrong numerical endpoint. Both binary A2B classes have a 15-gate witness at width three. At width four the three-word column bound is exact in both directions. Two-share A2B circuits realize the prefix condition. The text needs the security and tape hypotheses, the precise carry identity and a distinction between support and independence.

## Goal

Review the fourth pass through commit `6ce4075`, including its three preceding development commits. Compare the fourth pass of `docs/directions/P1.md` with `Masking/Explore/PINILimits/` and `MaskingTest/Explore/PINILimits/`. The new proofs and guards below are in `MaskingTest/Review/P1d/`, in namespace `MaskingTest.Review.P1d`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `Thirteen.lean` 12 to 15, description of `thirteenBody` | At `a = 1, b = r = 0` the carry word and t are zero. The intermediate result is 1. The description “retains only its carry” drops a. | “The word `(a + t) XOR t` equals a XOR the carry-in word of `a + t`. Add s to this result. Exchange s and t in the second output.” |
| Misleading | `Six.lean` `no_five` and both size corollaries, `Seven.lean` both size corollaries and minimum, `MaskCircuit.lean` `size_bound`, `MaskProof.lean` `exclude`, `P1.md` 909 to 912 and 953 to 960 | The definition paragraph states the security contracts. The short claims can be read as consequences of the gate basis alone. At any width `(a+b, a XOR a)` gives correct A2B and `(a XOR b, a XOR a)` gives correct B2A. Declare one word. Adding both mask gates gives four gates in `XorMasks`. The decoded wire fails `Good`. | “For well-formed correct two-share 1-PINI conversions at width at least three, `BinaryWord` requires at least six gates and `XorMasks` requires at least seven. B2A attains seven in `XorMasks`.” In the finite results say “no `Path` of the stated length with two `Good` outputs satisfying `Pair`”. In `size_bound` state the one-word basis and 1-PINI premise. |
| Misleading | `P1.md` 1019, `Joint.card_of_moves` | `[Nonempty R]` is essential. With empty R, one coordinate and one translation, every `Move` holds and the proposed inequality is `1 ≤ 0`. `rectangle` takes one initial tape explicitly. | “On a finite nonempty tape, the ability to translate each of d coordinates separately by the same p distinct group elements requires at least `p ^ d` tapes.” |
| Misleading | `PrefixTape.lean` introduction and `card`, `Columns.lean` `card_of_columns_a2b` | `Matches` preserves support. Duplicate one tape of `triangular 2 2`. The kernel proofs `duplicate_stores` and `nine_tapes` in `Support.lean` show that the prefix condition still holds and no function of the nine equiprobable values yields a fair bit. By counting, the record takes all eight triples, one twice. The three duplicated bit values each have probability 5/9. Their joint probability is 2/9. | “At zero input the support of the record contains a translate of every array of even words.” For columns use “The tape cardinality bound increases by a factor of 16 over the even-mask count.” |
| Weak | `SixChecks.lean` introduction and `firsts`, `P1.md` 953 to 956 and 1127 to 1128, `MaskSearch.lean` `hit` and `search` | The first 12 and 36 codes have passed `possible`. The 31 also exclude old codes. Four raw first values combine the two distinct input shares directly and fail the test. The third fixed target in `hit` is for A2B. | “After the zero test, 12 distinct first codes remain from the ports and 36 from the enlarged pool. For the latter, 31 are new. Check two fixed B2A targets and one fixed A2B target. The variable-partner search uses B2A.” |
| Weak | `Thirteen.lean` `thirteen_isPINIA2B` and `TwentyThree.lean` `twentyThree_isSNI` | The selector uses AND and NOT and the next two gates shift. Wire matching is a private step in the second proof. | “The three-bit selector circuit implements A2B and has 1-PINI.” “The four-bit circuit has 1-SNI by transfer from `goubinA2BOneRand 4`.” |
| Weak | `P1.md` 1174 to 1187, prefix attainment and the proposed interval | The general questions remain valid. The one-word two-share case and the four premises of the proposed interval now have witnesses in `Scope.lean`. | “For two shares and width at least two, `goubinA2BOneRand` attains the rounded prefix bound. General circuit attainment remains open. The interval specializes to `pairRecA2B` by `pair_a2b_interval` in the review tests.” |
| Cosmetic | `MaskCircuit.lean` `Lanes.Move`, `PrefixTape.lean` `count_points`, `Triangular.lean` `tape_card` | The first name is used in private proofs only. The two triangular counts repeat an induction. | “Use a private `Lanes.Move` and a common lemma for twice the sum of the first n natural numbers.” |

### Checked and found correct

* The reduction and the finite exclusions are kernel proofs. The compiled searches supply separate evidence. The interval endpoints, concrete sizes and word counts agree with the declarations.
* The row bound uses decoded correctness alone. The auxiliary column condition and the prefix condition impose different requirements on the wires. All four restricted classes have actual instances.
* `Overflow.layers` and `Packing.Data.base` now describe independent tapes. The third-pass report identifies its binary search hypotheses, the gadget witnesses, the nonempty tape premise of the cube inequality and the earlier test on `fifteen`.

### Gate classes and finite reduction

`IsPINIB2A` and `IsPINIA2B` in `PINIConv/LogA2B.lean` require valid output selections, decoded identity on every input and tape, and 1-PINI. Both use one input and one output with two shares each. Neither imposes `Complete`. One declared word suffices for `BinaryWord` only when `countOps outsideBinary = 0`. The only permitted symbols are XOR, addition and subtraction. Gate arguments can coincide. Layouts can omit or repeat sources. The two mandated values in `XorMasks` are semantic equalities at distinct gates, in any order. No reachability from the outputs is required.

The basis is a natural restriction for the two seven-gate B2A programs. The mask condition singles out their common intermediate values. `goubinB2AOneRand_xorMasks` and `oneWordB2A_xorMasks` give positions (0,1) and (4,0). The raw second output of the latter is the random word. Both have 1-SNI. Only the B2A result for the smaller class is an `IsLeast`. At widths zero and one, identity wiring already converts. Width two admits four gates in the binary basis. The lower bounds start at three.

**Kernel witness.** In `Binary.lean`, `binary_witness` checks both gate positions, the full wire simulation and correctness. Write `p = a XOR r` and `q = b XOR r`. The difference `(a+q) - (a XOR q)` is twice `a AND q`. The difference `p - (a-r)` is twice `r AND NOT a`. Their XOR and `r+r` replace the two shifts of `thirteen`. Both mask gates participate in the output computation. The three inputs and fifteen gate values have one-share simulations. The two outputs have the specified individual indices. This proves nonemptiness at a width inside the lower-bound range.

**Coverage.** `Lanes.moves` takes the zero tape and a single-wire simulation. Either the first or the second input can change to one with the wire fixed. Each wire may use its own permutation. The binary gates preserve zero. `gate_low` proves that the low three bits commute with all three operations. `raw` covers every port of the actual layout. `reduction` charges every gate outside the initial function list. It records the saved count, including later occurrences of initial functions. `pad` appends self-XORs. `size_of_no_path` uses both valid outputs and lifts arbitrary three-bit inputs and tape back to width k.

`Pair` ranges over all triples of three-bit words. The code samples 16 changes and 17 further triples. A necessary condition suffices for exclusion. The three packing lemmas handle XOR, carry separation and borrow padding. `possible_of_zero` gives the needed direction. `apart_sound` handles collisions modulo 8191 by checking full codes. In `two` neither, either or both outputs can be the last gate. `forbid` covers either orientation of the dependency on the previous gate, including both subtraction orientations. `no_repeat` treats repeated operands and repeated use of the partner. Coincident final outputs fail at (1,0,0). `exclude` lifts the last-two-gate argument through every earlier step. Duplicate packed values are harmless for membership.

`masks_checked` proves the concatenation of six blocks of six and tests both directions. This excludes four further gates. `representative` checks the first operation and both port choices. `flip_path` transports the entire path under exchange. `checked_b2a` and `checked_a2b` check seven representatives each. `no_five` excludes five steps from the ports. All of these steps have Lean proofs, including the transitions from a real program to the finite tests.

**Small widths.** The index table of `thirteen` selects 12 and 15. It has four additions. The output permutation arguments give 1-PINI. The compiled SNI decision rejects order one, consistent with the retained low bits. At width four the repeated product cancels in the first carry. `FirstCarry.keep` maps gate indices below ten to themselves and later ones to indices two higher. The input, gate and output equalities transfer correctness and 1-SNI. The costs are (13,1) and (23,1). Both PINI lower endpoints 5 come from `five_le_piniA2BGateComplexity`. The two upper endpoints come from the two circuits. `probing_gate_interval_of_pini` gives both lower endpoints 3 and copies both upper endpoints. The proof subtracts two in natural numbers before casting to `ℕ∞`, so l below two gives zero. The reverse transfer preserves l and adds two to u. The two gates are those of the input refresh.

### Arithmetic rows

`HasRowBudget` chooses one tape as a function of the second share for the whole trace. For each arithmetic gate and each bit, `RowBudget` permits a separate set of at most B Boolean functions of the first share. `SameAnswers` requires pointwise equality on that set. The functions work simultaneously for every second share. `SingleShare` requires a result to ignore one input for a fixed tape. The ignored input can vary by gate and tape. `SeparateArithmetic` quantifies over every fixed tape. It constrains results, so cancellation is allowed. The zero tape proves `SeparateArithmetic.rows`. Negation, addition and subtraction are arithmetic. `bitwisePair` counts XOR, OR and AND. Both shift directions form a third disjoint set. The high-bit row count uses one extra binary combination at the output decoder. The sum of the two bounds gives `2 * Nat.clog 2 k ≤ c.size + 1`. Neither proof needs PINI or valid output selections.

**D, exact small case.** At widths zero and one, wiring costs zero. At width two the least correct size in `SeparateArithmetic` is three. The kernel example `plain` in `Scope.lean` returns XOR and the shifted AND and fails 1-PINI. Here is a paper lower bound. Fix the zero tape and inputs in {0,1}. Output bit one must decode to AND of the low bits. Its rectangle XOR is one, so some output bit must depend on both inputs. A first gate cannot do this at bit one. Arithmetic results are local, shifts are unary and bitwise operations see zero high bits. For a second gate, a bitwise operation still has at most one varying high-bit operand, apart from duplicating the first gate. A shift can move a mixed low bit up only by shifting the first gate left by one. Its low bit is then zero, so the other output must be the first gate and its low bit must be parity. The shifted parity cannot distinguish (0,0) from (1,1), and the high bit of the first bitwise gate is constant. This rules out two gates. The row bound gives one at width two.

`thirteen_budget_iff` excludes `thirteen` by the four distinct rows at second shares 2 and 3 for every choice of both tapes. The tape `b >>> 1` suffices for budget two. The review checks the exclusion in the kernel. `twentyThree` uses only Boolean operations and shifts. The same holds by program inspection for `goubinA2BOneRand` and the direct prefix tree. The guards check arithmetic counts at the sampled widths. `reuse_spec` proves zero arithmetic operations and one-probe security for every width. The bare circuit fails the PINI check at widths two and three. `separateArithmetic_refresh` covers its two-gate arithmetic refresh. `separateArithmetic_reuse` proves the resulting contract and cost for every width.

`Rows.lean` in the review gives smaller secure examples. At width two let `v = b XOR r`. Return `a+r` and `v XOR ((a AND v) <<< 1)`. The only arithmetic gate reads a and r. The kernel theorem `five_spec` proves the class condition, cost (5,1), correctness, 1-PINI and 1-SNI. The four-gate lower bound therefore places the 1-PINI minimum in this class between four and five. The kernel also checks that the existing four-gate example `a2bTwoBit` lies outside the class. Its final subtraction depends on both inputs at tape zero. At b = 1 the result changes from 1 to 3 as a changes from 0 to 1. At a = 0 the result is b.

At width three `seventeen` adds the same shifted random word to both inputs. The remaining gates use Boolean operations and shifts. The kernel checks class membership and cost (17,1). Guards check the builder, correctness and 1-PINI. The first three circuit columns below use compiled counts from `Scope.lean`. The gap is the least listed secure cost less the row lower bound. The selection gives upper bounds on the class minimum.

| Width | Row lower bound | One-word Goubin variant | Refreshed reuse | Direct tree | Special circuit | Best listed gap |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 1 | 15 | 11 | 29 | `five` 5 | 4 |
| 3 | 3 | 20 | 20 | 29 | `seventeen` 17 | 14 |
| 4 | 3 | 25 | 25 | 53 | `twentyThree` 23 | 20 |
| 8 | 5 | 45 | 43 | 77 | | 38 |
| 16 | 7 | 85 | 63 | 101 | | 56 |
| 32 | 9 | 165 | 80 | 125 | | 71 |
| 64 | 11 | 325 | 96 | 149 | | 85 |

### Joint support and circuit costs

* `Joint.rectangle` needs an additive commutative group, matching away from one changed input, decoded totals, distinct indices and an initial tape. The rectangle returns to zero. Its compensating coordinate is forced by the total. `card_of_moves` injects an array of translation choices into the tape. No distribution law is used.
* `columns` takes majority bits 1 and 2, starting at bit zero. `WithColumns` existentially chooses an auxiliary two-bit share at every index. Its joint matching uses all unaffected outputs and auxiliary shares at once. Neither physical wires for the auxiliary shares nor independence is required. The reported five changes for A2B isolate both auxiliary directions, also after reduction at width three. B2A generates all even changes from 2 and cancels the even parts. Both proofs require `3 ≤ k` and a finite nonempty tape. The bound is `2^(2*k+2)`, strictly larger than two words. Correctness suffices alongside the column hypothesis.
* **Kernel witness.** `Columns.lean` in the review proves `column_minimum` in both directions. The two-word `cycleFour` fails the condition. Append a gate-free identity with a fresh, observable input port. Split the third word into two two-bit pads. The third auxiliary share is their XOR with `columns x`. For every change, 2-PINI matches the two unaffected outputs on the old tape. `match_pads` matches the two unaffected auxiliary shares independently. The resulting circuit is complete, well formed, correct and 2-PINI. It still has 205 gates. Only the auxiliary functions use the additional word. This shows exactly how much freedom the class allows.
* `PrefixTape.total` includes the current input. `StoresPrefixes` chooses actual gadget wires, permits aliases and requires the last row to select the actual output wires. `StoresPrefixes.implements` uses that row. The matching condition covers all rows at all other indices with one common tape. `card` uses just matching and row decoding. With `s = n+1` and `p = n*(n+1)/2`, the cardinality is at least `(2^(k-1))^p`. Applying this to `2^(k*c.randCount)` gives `p - p/k` whole words at positive width. For `k ≥ 2` this implies `n*(n+1) ≤ 4*c.randCount`. For n zero or k at most one, the cardinality lower bound is one.
* `triangular` exposes the padded even-mask rows, with one tape per row. `triangular_stores` and `triangular_isPINI` match rows by a product of permutations. `tape_card` counts the product. `isLeast_card` ranges over `R W : Type`, finite nonempty R, decidable equality on W, and any gadget satisfying `StoresPrefixes` and order-n PINI. The report correctly labels the witness as a gadget. The cardinality minimum can be smaller than a whole-word tape. At n = 2 and k = 2 it is eight, between the one-word and two-word cardinalities 4 and 16.
* **Kernel witness.** `two_prefixes` uses the first input and the constant probe `none` for row zero and both output wires for row one. It applies to every complete two-share `IsPINIA2B`, including `goubinA2BOneRand k`. Thus the rounded prefix minimum is one word for two shares at every width at least two.
* **D, paper argument for more shares.** In `CGV14/Program.lean`, each successive accumulator of `cgvA2B` gives a row. For fixed prior accumulator and fixed product masks, bit j of each output of `secAddM` is the XOR of the two operand bits at j and a carry depending only on lower operand bits. This follows from the last left shift in `secCarryM` and the bitwise products. Prescribe the new row and solve for the second operand from low to high. Decoded correctness forces that operand to have the required XOR total. `reshareM` can realize any such operand by choosing the masks of the first s−1 positions. Each step has fresh coordinates. This realizes any row sequence with the required totals. Preserve every entry away from the changed input index and adjust that index to restore each total. The general `StoresPrefixes` statement for this program is **not proved** in Lean here.
* `wordCosts` uses s shares and order n with valid outputs, correctness and PINI. The two direct intervals use positive width. At s = 1 the wiring cost is zero. At k = 1 the lower bound vanishes. `directA` takes the minimum with `3 * ksRounds k * pairCount s`. Its saving is exactly the pair count for s at least three and width at least two. The B2A comparison at s at least four uses the width-one intercept, the positive `directStep` and the BCZ limit. `WidthFits` implements the strict comparison including the last admissible width. `pair_a2b_interval` in `Scope.lean` supplies all four hypotheses of `two_per_pair_interval` for n and k at least two. This improves the general endpoint. For three shares the separate cyclic witnesses can still be cheaper.

### Evaluations and proof hygiene

I ran each new original test separately with an 80 second limit. Elapsed seconds including startup were 23.1 for `MaskSearch`, 38.6 for `Finite`, 4.7 for `ShortCarry`, 8.5 for `FirstCarry`, 7.5 for `RowChecks`, 5.1 for `ColumnChecks`, 6.6 for `PrefixChecks` and 3.7 for `Triangular`. All passed. `MaskSearch` generates three distinct new codes before testing a fourth operation. The fixed partners are r and `b XOR r` for B2A and r for A2B. `Finite` checks both directions from both pools. Neither test establishes the real-circuit reduction. The selector guards check all inputs and all words. Only the four-bit original test checks SNI. The review adds the three-bit SNI decision.

`RowChecks` tests counts and four-row separation. `ColumnChecks` tests the algebra at width five. `PrefixChecks` checks the indicated differences, the direct savings grid, two B2A cases and the eight rows of cost functions. The review also checks all five nonspecialized pairs of endpoints. `Triangular` checks the row and final decoders on the eight tapes. The joint matching proofs are separate. I found no discrepancy with the supplied coordinator values.

The report records about 285, 283 and 430 seconds for `MaskChecks`, `SixChecks` and `SixA`. These are module times for respectively twelve, seven and seven main reductions. They give no per-declaration heartbeat margins. I did not repeat those builds. In review experiments a direct kernel reduction of the whole binary security decision reached 45 seconds. A combined scope check with a kernel count on the four-bit program reached the 65 second limit. The binary proof uses wire lemmas and kernel-checked equalities. The four-bit arithmetic count is a guard. All five review modules built in under 60 seconds each with the default Lean limits.

### Earlier work

These comparisons use the local search notes. The labels in parentheses are the notes' evidence for the papers.

* Note 02 §§1 and 2 reports Goubin 2001 at seven B2A operations (five XOR, two SUB) and `5*k+5` A2B operations for positive k, with one word (V through Gao et al. and S). The original circuits have first-order probing proofs in this library. They fail NI from width two. The one-word variants have 1-SNI. The restricted seven-gate minimum establishes a converse for the stated class. At widths three and four, the new A2B counts 13 and 23 compare with 20 and 25. The three-bit witness has the weaker output guarantee. The four-bit witness retains 1-SNI.
* Note 02 reports Coron, Großschädl, Tibouchi and Vadnala 2015 at logarithmic first-order A2B cost with a prefix adder and three words (S). The row result is a conditional logarithmic lower bound in the word model. Note 02 §5 separates bit and word gates. The project result on bit AND counts uses a different cost. The table methods of Coron and Tchulkine 2003 and the corrections discussed in Van Beirendonck et al. 2021 use lookup costs (V through the latter).
* Note 04 §§1 and 2 reports the binary compression bounds of Belaïd et al. 2016 (V), at least d random bits for d at least two and d+1 for d at least three. It discusses their 2017 finite-field bounds under structural conditions (V). The local observable-tape NI multiplication bound of `⌈d/2⌉`, the stronger ring result in the library, and the SNI refresh counts are project derivations. These results have other functional and observation hypotheses. The joint column and prefix bounds use support under specified changes.
* The search of this project found no earlier matching statements for the two gate exclusions, the small circuit contracts, the interval transfers, the row or joint bounds, or the retained-prefix minimum. The direct intervals combine earlier local circuit costs and tape bounds. The search provides no priority evidence.

## Improvements

1. Include the explicit binary, column and prefix witnesses beside the class definitions. Distinguish physical intermediate wires from auxiliary functions in each minimum.
2. Prove the accumulator realization argument for `cgvA2B` and identify exactly when a full-order circuit can attain the rounded prefix bound.
3. Share the packed search predicates with the test driver and split the slow representative reductions into timed blocks with a proved coverage equality.

## Not examined

I did not repeat the coordinator's full build, trust audit or declaration comparison. I did not rerun earlier standalone searches or open external papers.

## Not done and open points

**Not proved** here are a binary A2B construction for every width, the exact correct-only row-class minimum at widths above two, unrestricted gate minima at widths three and four, and general circuit attainment of the prefix bound. The shortest positive-width nontrivial row example above has a paper minimality argument. The review adds no library declarations.

## Sources

* V. Project `README.md`, `docs/research/README.md`, the fourth-pass section of `docs/directions/P1.md`, the named new original tests and the five review tests. I checked the cited Lean statements and the relevant proofs against the local sources.
* D. The class witnesses, counterexamples, case arguments and comparisons. The literature discussion uses local notes 02 §§1, 2 and 5, 03 §1 and 04 §§1, 2 and 5. No external paper has label V from this review.
* M. No literature claim from memory.

## How to check

Run each command separately.

```sh
timeout 90 lake build MaskingTest.Review.P1d.Binary
timeout 90 lake build MaskingTest.Review.P1d.Columns
timeout 90 lake build MaskingTest.Review.P1d.Scope
timeout 65 lake build MaskingTest.Review.P1d.Rows
timeout 60 lake build MaskingTest.Review.P1d.Support
timeout 80 lake env lean MaskingTest/Explore/PINILimits/MaskSearch.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/Finite.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/ShortCarry.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/FirstCarry.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/RowChecks.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/ColumnChecks.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/PrefixChecks.lean
timeout 80 lake env lean MaskingTest/Explore/PINILimits/Triangular.lean
```

## Deviations from the rules

None.
