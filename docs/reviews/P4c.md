# Independent review of the third pass on joined PINI results

## Verdict

**Accept with corrections.** I found no false main Lean statement or incorrect numerical result. All four review modules built by name. The review proves the full frontier for one addition and the width criterion including small cases. Two evaluations of expanded networks timed out. Checks using circuit components and proved cost formulas confirmed all 96 reported minima and their witnesses.

## Goal

Review commit `975214e` as merged in `824e07f`. Check the circuit classes, costs, thresholds, growth rates, frontiers, realizations and claims about earlier work. “Report” refers to `docs/directions/P4.md`. Library file names refer to `Masking/Explore/PINIJoined/` unless qualified. Review tests are in `MaskingTest/Review/P4c/`. A cost pair counts word gates and declared random words, in that order. Write `n` for the share count, `d=n-1`, `k` for the width and `t` for the order. A sum of `m+1` operands needs `m` additions.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | Report 316, 472 to 478. `Combined.lean` 159, `combined_frontier` | The theorem inserts one gate minimizer into a list of five costs for one addition. The statement about all 48 pairs needs a further argument for general inputs with specialized outputs. At `k=32,m=2` the new pair `(152,19)` is nondominated. The nine-pair gate minimum is 164 and the direct minimum is 248. | “The first saving lengths for the two minima agree for nine and 48 pairs. For **one addition with the three direct alternatives included**, both families give the same nondominated costs. The theorem `combined_frontier` checks insertion of the gate minimizer.” Use `full_frontier` below for the whole family. |
| Misleading | Report 311. `SumWidths.lean` 149 to 175, `compact_vs_prefix_sums_iff`, `compact_vs_prefix_sums` | `PrefixInput` in `ConversionCosts.lean` 33 is a disjunction of three circuit equalities. It imposes no general structural test for a prefix loop. The weaker corollary discards its positive-length premise. | “For `ksB2A`, `recB2A` and `xorRecB2A` with any return conversion, direct summation never costs more. At `n ≥ 2` it saves both resources for every `m ≥ 0`.” Cite the equivalence for the last sentence. |
| Misleading | Report 308. `SumWidths.lean` 37, `twoSum_vs_compact` | At width two the two minima first save at `m=2`. The pair `evenB2A`, `logA2B` costs `(24m+49,m+5)` against `(28m,3m)`. Its first savings occur at 13 and 3 additions. `Thresholds.lean` proves both cutoffs. | “The first table gives the strict width sets for each pair at one addition. The second gives the least numbers of additions for the separate gate and word minima over the nine pairs.” |
| Misleading | `FixedLength.lean` 13 to 15, 60, 89 to 91, 104, 122, 144 to 161, 187. `PathGrowth.lean` 89, `path_logarithmic` | The smaller increment is for the XOR A2B. Each balanced B2A pays at least twice a direct increment. At one share `xorInputStep 1 = 5` but `xorRecB2A` uses zero gates for all widths. Both minima stay at `(m,0)`. For `(n,m)=(1,2)` the width functions give `(2,4)`. For `(2,1)` they give `(4,4)`. Neither case permits a saving. | “For `n ≥ 2`, the increment of `xorRecA2B` per extra round is less than twice the large-branch increment of `compactAdd` in each resource.” Qualify both B2A increment comments and the affine B2A result with `n ≥ 2`. Use “First saving width among the fifteen paths for `n,m ≥ 2`” on both width functions and their theorem. Use “At fixed `n ≥ 2`” on both growth comments. |
| Misleading | `Layout.lean` 98 to 101, `compactAfter_four_minimum` | At width one `compactAdd 4 1` costs `(4,0)`. The fixed composition with `fourRefresh` costs `(118,15)`. The refresh itself needs four words for 3-SNI at this width by `Masking.Joined.sniComplexity_xorRefresh_four_one`. At width two the corresponding costs are `(112,18)` and `(118,15)`. | “For four shares and `k ≥ 2`, `fourRefresh` minimizes words among complete, well-formed 3-SNI XOR identity refreshes before `compactCore`. The composition saves three words and costs six extra gates relative to `compactAdd`.” |
| Misleading | `JoinedGates.lean` 26, 34, 43, 47, 51, 55, `gate_intervals_joined` and the individual minima | The predicates require order-one PINI. The library also has a one-probe class `IsSecureA2B`. For `k ≥ 2`, `ksA2B_isProbingSecure` and `PINIConv.ksA2B_not_isPINI` separate the security requirements. | Use “two-share order-one PINI gate minima” in the interval and joint comments. Use “Two-share order-one PINI A2B requires at least four gates for `k ≥ 2`” and “The two-share order-one PINI A2B minimum at width two is four gates.” Use the corresponding B2A wording. |
| Misleading | Report 564, `conversion_word_bounds` | `Costs.lean` 84 specializes to BCZ, Coron and CGV. The last clause of this row quantifies over arbitrary correct PINI circuits with `d < k`. | Keep both `mul_le_randCount` citations. Replace the last citation with `Masking.PINILimits.le_randCount_of_isPINI_b2a` and `Masking.PINILimits.le_randCount_of_isPINI_a2b` in `PINILimits/RandomSpace.lean` 315 and 325. |
| Misleading | Report 558, `reducedB2A_optimal`, `reducedA2B_optimal` | The optimality statements give the original size, correctness, PINI and the minimum random cardinality. Equality of the retained wires under `shiftMask` uses separate lemmas. `KeptWire` excludes raw random port 2. | Add `Masking.PINIJoined.reducedB2A_wire` and `Masking.PINIJoined.reducedA2B_wire` from `EvenMask.lean` 225 and `EvenA2B.lean` 483. |
| Weak | Report 304, 320 and 596, `gate_minima_two_joined`, `compactAfter_four_minimum` | The two-share lower bounds are in `PINILimits/Four.lean`. The two witnesses are in `PINILimits/Gates.lean` 124 and 134. The four-share minimum theorem gives a saving of three words relative to the wrapper. | Write “The lower bounds use `PINILimits.Four` and the two witnesses use `PINILimits.Gates`.” Add `Masking.PINIJoined.compactAdd_cost` for the substitution `3R · 6 - 3 = 18R - 3`. |
| Weak | `MaskingTest/Explore/PINIJoined/Paths.lean` 37 to 49 and 84 to 97. `CostTable.lean` 78 to 82 | The boundary guards reconstruct the threshold functions locally. The table prints winners with `#eval`. A change to an exported width function could pass all those guards. | Import `Masking.Explore.PINIJoined.FixedLength`. In `boundary` use `let G := gateStart n (bczGates n + 1)` and `let W := wordStart n (bczRand n)`. In `lengths` use `let G := gateWidth n m` and `let W := wordWidth n m`. Keep the independent comparisons at both adjacent widths. The review module `Table.lean` checks the printed values. |
| Weak | `FixedLength.lean` 30, `split_bound`, and 70, `xorRecA2B_affine` | `PINIConv/RecBounds.lean` 24 has the identical private statement `Rec.split_sq`. The induction for affine tree sums already exists in `PINIConv/RecWidth.lean` 24. | Expose `theorem split_sq` with “The squared sizes of a balanced split satisfy the rounding bound.” Replace `have := split_bound n` by `have := Rec.split_sq n`. Expose `theorem affine` with “A tree sum preserves an affine decomposition of node costs.” Apply `Rec.affine` to the two node identities from `xor_merge_cost` and `Rec.words_eq`. |
| Weak | `BestPaths.lean` 53 to 56, `InputChoice.bounds` | The extension of `bczRand_le_coronRand` to zero and one share repeats `PINIMixed/PrefixCosts.lean` 90 to 93. | In `PrefixCosts.lean` use the existing case proof for `theorem bczRand_le_coronRand_all (n : ℕ) : bczRand n ≤ coronRand n` with “BCZ uses at most the Coron word count at every share count.” Use `have hc := bczRand_le_coronRand_all n` here and `have hw := bczRand_le_coronRand_all n` there. |
| Cosmetic | `CompactProof.lean` 17, 231, `compactAdd_savings` | The difference is `2 + (R-1)*(2*n²-n)`. The two constant gates are saved even at `R=1`. | “For `n,k ≥ 2`, the compact adder saves two constant gates once and `2*n²-n` more gates for each of the `R-1` full rounds.” |

### Checked and found correct

* **Gate class.** `PINIConv.IsPINIA2B` and `IsPINIB2A` require a well-formed two-share word circuit, decoded identity on every input and tape, and PINI at order one. The infimum of the gate counts in `ℕ∞` has no completeness premise or tape limit. An empty class gives `⊤` by `minCost_eq_top_iff`. Witnesses exist at every width. Wiring costs zero gates and zero words at `k ≤ 1`. At width two each direction attains four gates and the least word count under `size ≤ 4` is one. The unrestricted gate lower bound makes every witness under that cap use exactly four.
* **Endpoints.** Write `R = max (Nat.clog 2 (k-1)) 1`. It equals one through width three. The A2B witnesses are `goubinA2BOneRand` with `10+5*(k-1)` gates, `logA2B` with `28R-1`, and `xorRecA2B 2 k` with `24R+7`. Their word counts are 1, 4 and `3R+1`. The first gate count is `5k+5` for positive widths. The second subtraction never truncates. `oneWordB2A` supplies seven gates. `gate_intervals_sharp` takes four at width two and the stated bounds from width three. The proposed five-gate specialization has only conditional support in this tree.
* **Cells and networks.** Both prefix wrappers use the actual circuit counts. For `k ≤ 1 ∨ n ≤ 1` they use `(n,0)` with share-wise XOR at small widths and share-wise addition otherwise. `MNet.Performs` gives typing, Boolean outputs, correctness for each tape, PINI at `t`, probing security if `t < n`, exact counts and `CircuitFor`. The latter gives a well-formed circuit at that order with the decoded function and costs. It leaves completeness and a tape bijection unspecified. At zero shares decoded values are zero and no probing order satisfies `t < n`. At one share only order zero does. Width zero has one possible word. A key selector `ℕ → Fin r` requires `r > 0`, even for zero rounds.
* **Nine pairs.** For either seven-gate input the strict gate sets are widths 4 through 15 or 18 through 20 with Goubin, and 4, 6 through 8 or 10 through 12 with the even output. The logarithmic output never saves gates. All three rows with the even input fail to save gates. For all inputs the word thresholds are 4, 4 and 6 in that output order. `twoGateAdder` never ties compact in gates. Among the nine, Goubin minimizes output gates through 26 and `logA2B` from 27. Among the 48, Goubin minimizes through 24 and the balanced XOR A2B from 25. Both families have first saving lengths 1 on `GateWidths` for gates and from width 4 for words, 2 at the remaining widths from two, and none at smaller widths.
* **Fifteen paths.** `InputChoice.valid` and `OutputChoice.valid` supply complete, well-formed, correct circuits with PINI at every order. `path_circuits` gives `ConversionUse` for addition and rounds, and `Performs` for each sum. `path_minima` gives separate attained minima. The input choices reduce to `prefixB` (Coron through two shares, BCZ thereafter) and `xorRecB2A`. The extra constant gate is included. The XOR output saves gates over the balanced output at internal nodes and ties it in words. Against `ksCgvA2B`, use the balanced gate comparison for `n ≠ 2`, the word comparison for `n ≥ 3` and zero balanced words for `n ≤ 1`. At two shares the XOR and prefix CGV counts are `(24R+7,3R+1)` and `(30R+2,3R+1)`. The three specialized outputs enter only the larger comparison. At `n ≥ 2` even the cheapest general output exceeds both compact costs at every width.
* **Two bits.** `twoBitSum_minimum` gives a single pair with `Performs` for every `m,t`. The lower bound uses four gates on each of the `m+1` input conversions and on the output, plus `2m` share-wise gates. `convSum_rands_lower` gives `m+2` words independently. Completeness is available for the witness and unnecessary for the lower bound. `twoBit_frontier` keeps `(14,3)` and `(16,2)`. Both dominate the two prefix choices. These are minima within the specified conversion architecture.
* **Layout and realization.** `pairOffset_in_range_iff` and `pairOffset_endpoints` agree with `pairOffset_lt_iff` and `pairOffset_fibre` in the earlier review file `Rows.lean`. Invalid pairs return the list length. At `n ≤ 1` there is no in-range position. `seqCircuit_complete_iff` generalizes the argument of `Ports.lean` to arbitrary signatures. It concerns source coverage of the first circuit. `seqMap_surjective_iff` concerns random ports of the second. The two `after` equivalences and `compactAfter_four_minimum` agree with `Ports.lean` and `Refresh.lean`. The latter minimum fixes the core. It places no lower bound on arbitrary adders.
* **One circuit for both comparisons.** `Realized.lean` strengthens `MaskingTest/Review/P4b/Costs.lean`, `prefix_path`, and uses the linear comparison from `MaskingTest/Review/P4/Comparison.lean`. Each result gives one well-formed circuit before quantifying over orders. One tape equivalence preserves every output tuple. For the prefix result use a complete, well-formed, correct B2A with PINI at `n-1`, for example `prefixB`. Both direct gate counts are strictly smaller. Strict word savings require exactly `2 ≤ n ∨ 0 < B.randCount` in the prefix comparison and `2 ≤ n` in the Coron and CGV comparison.

### Thresholds and growth

For a fixed cost `f`, marginal cost `p` and direct cost `d`, the strict test is `f + m*p < m*d`. It requires `p < d`. The first length is then `f/(d-p)+1` with natural division. For gates, `p=B.gates+n` and `f=B.gates+A.gates`. For words, `p=B.rands` and `f=B.rands+A.rands`. At two shares and width one, wiring leaves a marginal gate cost of two, so every length ties. At `m=0` the direct sum is the identity and the other path still converts in both directions.

`firstWidth i s p` inverts `p < i+(R-1)*s` for `s > 0`, `k ≥ 2`. It returns two for `p < i` and `2^((p-i)/s+1)+2` otherwise. The offset of two accounts for strictness and the argument `k-1`. `exists_saving_iff` tests a given pair of cells at its width. A width-independent input cost gives one cutoff as in `bcz_saving_iff`. The output can change the least length. These numerical comparisons apply to arbitrary `Conv` values. Correctness needs the cell contracts.

`path_savings` reduces strict savings to `prefixB` and `xorRecA2B` even when the balanced input has a smaller count. `path_widths` allows any length. At `m=1`, `compact_lt_minima` excludes both savings for `n ≥ 2`. At `n,m ≥ 2` subtracting the output tree increments from `m` direct increments leaves positive steps by `tree_steps_lt`. This justifies both applications of `firstWidth` in `fixed_length_widths`.

| Theorems | Fixed parameters | Varying parameter and conclusion |
| --- | --- | --- |
| `compact_quadratic`, `path_quadratic` | Direct adder at `k ≥ 2`. Paths at any `k,m`. | Both costs grow as `Θ(n²)`. The compact adder at `k ≤ 1` costs `(n,0)`. |
| `path_logarithmic`, `compactAdd_size_isThetaAtTop`, `compactAdd_randCount_isThetaAtTop` | `n ≥ 2`, also `m` for paths | Both costs grow as `Θ(Nat.log 2 k)`. |
| `compact_littleO_bcz`, `compact_eventually_lt` | Any `k` | As `n` grows, each real-valued compact cost is little-o of the corresponding BCZ cost. Eventually the direct sum beats the fifteen paths for every `m` at once. |
| `paths_eventually_lt` | `n ≥ 2` | As `k` grows, both minima eventually beat compact for every `m ≥ 2` at once. |

The sentence on the absence of a uniform share threshold at report line 448 follows from the last row. The original pass states it in prose. The review proves it with a single pair of circuits working for every length in the given range.

### Frontier and reference tables

`Dominates` uses weak improvement twice and strict improvement at least once. `OnFrontier` tests membership and absence of a dominator. Two implementations with identical costs have the same status. The following sets agree with the report and the three frontier theorems. The direct list contains exactly the first three entries. At `n ≤ 1` they all tie for every width.

| Cost | Direct, `n ≥ 2` | Direct with either the gate representative or both representatives, `n=2` |
| --- | --- | --- |
| `carryAdd` | `k ≤ 8` or 10, 11 | `k ≤ 4` |
| `ksPiniAdd` | `k ≤ 1` | `k ≤ 1` |
| `compactAdd` | `k ≤ 1`, 3 or `k ≥ 8` | `k ≤ 1`, 3, 16, 17 or `k ≥ 21` |
| `twoGateAdder` | absent | `k ≥ 4` |
| `goubinAdder` | absent | `k ≥ 4` when included |

The representatives tie through 26 and give two distinct frontier costs from 27. The gate minimizer over the 48 pairs belongs to the one-addition frontier exactly at widths 4 through 24. At width 32 the four costs in report lines 529 to 531 are `(124,15)`, `(143,18)`, `(155,6)` and `(181,3)` in the printed order.

I checked each of the 46 reference rows against the named declarations. All names resolve in the printed namespaces. The exact, upper bound and lower bound labels agree with the claims. I found no stale row in this revision.

| Report lines | Rows | Checks and qualifications |
| --- | --- | --- |
| 558 to 569 | 12 | The two reference changes above support the wire and arbitrary-circuit clauses. The gadget minimum uses a finite nonempty tape. The full-order theorems use `d+1` shares. The order-one A2B value two requires `2 ≤ k ≤ n`. The width-two result includes order zero. |
| 575 to 580 | 6 | The wiring, four-gate witnesses, interval bounds and exact even-mask, logarithmic and XOR costs have the printed ranges. |
| 589 to 598 | 10 | The four small branches, large formulas and strict thresholds agree. `compactAdd_save_words` gives existence. Its proof supplies the stated refreshes. The four-share optimum uses the extra cost citation above. The two-bit and fifteen-path rows specify different comparison sets. |
| 609 to 619 | 11 | The BCZ, Coron, CGV and prefix formulas count the constant gate. The balanced correctness, SNI, PINI, uniformity and probing statements have the stated quantifiers. The XOR savings count the extra root for B2A on nonleaves. The root lower bound holds even at small widths. |
| 629 to 635 | 7 | The register lower bound covers every `n,k ≥ 2` at order one. The positive-order word minimum uses two shares and the register-mark condition. The registered triples include registers in the gate count. The ARX and addition results concern the extended network probes. |

### Independent Lean checks

The review declarations use the namespace `MaskingTest.Review.P4c`.

| File | Check | Evidence |
| --- | --- | --- |
| `Frontier.lean` | Kernel, `full_frontier` | For every width and cost pair, membership in the frontier of all 48 pairs and three direct choices is equivalent to membership in the frontier of the five representatives. For a general output, compact dominates. For a specialized output, replace the input by `oneWordB2A` using the bounds 7 and 1, then apply `two_representatives`. The reverse implication uses inclusion and weak improvement. |
| `Thresholds.lean` | Kernel, `leaf_costs`, `width_criterion` | At `n ≤ 1` the two path minima equal `(m*n,0)`. Over all naturals the exact tests are `2 ≤ n ∧ 2 ≤ m ∧ gateWidth n m ≤ k` and the same with `wordWidth`. |
| `Thresholds.lean` | Kernel, `no_uniform_share_threshold`, `rounds_iff` and two examples | For any cutoffs `N,K` there are `n ≥ N,k ≥ K` where the same pair saves both resources for every `m ≥ 2`. In ARX the exact condition for each strict saving is a positive round count and the corresponding one-addition saving. The examples prove the width-one wiring tie and the width-two cutoffs 13 and 3. |
| `Boundaries.lean` | Compiled guards | Every width from 0 through 34 and widths 64, 65, 66. All nine rows, all 48 pairs, the direct circuits at 0 through 4 shares, both representatives, ties and all cited boundary widths. The sum checks use `m=0,1,2,3,15`. The guards read actual component counts, including `addGadget`. |
| `Table.lean` | Kernel example and compiled guards | At eight shares the cost theorems and kernel evaluation give BCZ `(1830,374)` and Coron `(2560,740)` for all widths. The guards use actual components for all other costs. They check each named witness and compare every candidate for all 16 rows, three lengths and two resources. They also check the restricted direct choices and all 16 pairs of first widths. |

The cost table adds `cgvA2B` as a fourth general output. This gives 20 conversion pairs at general share counts and 56 at two shares. The short direct alternatives occur at three and four shares. At `(4,32)` one addition has minima 524 gates with the ring refresh and 87 words with `fourRefresh`. At `(8,64)` sixteen operands give 33959 gates and 6820 words with BCZ and the XOR return. I found no discrepancy with the coordinator's sample.

### Original checks and proof hygiene

* `Joined.lean` checks the two four-gate circuits with `fastIsPINI` at order one. The pair checks at widths 0 through 67 use component costs. The length checks use 0 through 4 additions. For words they use the one-word input cost shared by both seven-gate B2As. The small network checks assemble the direct sums and rounds.
* `Frontier.lean` computes direct costs at 0 through 5 shares and widths 0 through 20, 32 and 64. It uses the fixed contributions 16 and 2 in the two-share path tests. It checks assembled width-two conversion sums at 0 through 4 additions. `Paths.lean` checks component counts, adjacent widths, increments and sampled growth inequalities. The general growth claims have separate proofs.
* I timed the 13 new library files separately. With detailed traces, `twoBitSum_minimum` took about 21.6 seconds of the 26.5 seconds for `TwoBitPath.lean`. With the ordinary profiler the whole file took 3.4 seconds, including two `refine` steps at about 0.8 seconds each. The detailed trace of `two_frontier_both` took about 2.8 seconds. The main cost in `Pareto.lean` was arithmetic reasoning after unfolding membership. I found no slow `decide` near a limit.
* Names and namespace placement follow the surrounding files. Only the private helper `attain` uses `prefixB_choice` in this revision. It could be private. Its public statement is also a useful membership certificate for clients of `path_circuits`. The new common lemmas `mul_ksRounds` and `isPINIA2B_goubinA2BOneRand` have the needed signatures. The earlier comments on the two regional budgets, port coverage, pair offsets and the refresh range now match the proofs.

## Improvements

1. State the frontier directly over all candidates. The review's `Available` and `full_frontier` quantify over costs, preserve ties and cover general inputs paired with specialized outputs.
2. State the full-domain saving equivalences and the order of the growth quantifiers. The review's `width_criterion` and `no_uniform_share_threshold` handle the leaf cases and give a common witness for both resources and all lengths of at least three operands.
3. Separate repeated ARX rounds from a sum with a single return conversion. Use `rounds_iff` for the former. Keep executable checks of each reported winner and each public width function as in `Table.lean` for the latter.

## Not examined

I did not repeat the coordinator's full build, axiom audit or base-declaration checks. I did not read external papers or inspect changes outside the merged revision. The review concerns the stated probing and register models. It gives no timing or leakage measurements of physical devices.

## Not done and open points

The exact unrestricted conversion gate minima from width three and a global frontier over all PINI adders are **not proved** here. I did not change library files or the original tests. I did not apply the proposed changes to helper visibility. The review proofs remain in test modules.

Direct evaluation of a large assembled sum and of a batch of assembled conversion networks reached the respective 90 and 30 second limits. The boundary and table checks use actual component counts with the proved composition formulas. Small assembled ARX cases ran at two shares, width one and 0 through 2 rounds. I did not expand the exponential eight-share BCZ and Coron programs.

## Sources

**V** means the full indicated local text or indicated section read in this session. **M** marks memory. **D** marks my derivations or comparisons. The evidence levels of the local literature notes apply to the papers they discuss.

* **V** `README.md`, `Masking.lean`, `docs/directions/B4.md`, `docs/directions/P4.md`, `docs/reviews/P4.md`, `docs/reviews/P4b.md`, the important helpers in `docs/proofs/REPORT.md`, the thirteen new modules and four tests, and the earlier declarations and review proofs identified above.
* **V** `docs/research/README.md`, `docs/research/02-conversion-algorithms.md` (note 02), the PINI definition and composition in note 03 §§1.7 and 3.2, and the refresh table and conversion search in note 04 §§2.1 and 5. For the origin of the prefix recursion I also read the sources section of `docs/directions/C2b.md` and the module documentation of `Masking/Gadgets/KoggeStone/Circuit.lean`.

### Earlier work and scope of the comparison

| Result group | Earlier work and difference |
| --- | --- |
| Gate intervals and two-bit optimum | **V** Note 02 rows 1 and 2 give Goubin (CHES 2001), seven B2A operations (five XOR and two subtractions) and `5k+5` A2B operations at positive width. Row 9 gives Coron, Großschädl, Tibouchi and Vadnala (FSE 2015), logarithmic addition and A2B. The note leaves the exact FSE count unconfirmed. **D** At `k ≥ 2` the original local Goubin circuits fail order-one PINI by `goubinB2A_isPINI_iff_order` and `goubinA2B_isPINI_iff_order`. The bounds use the local PINI variants and count the refresh in `logA2B`. The lower bounds and four-gate witnesses already occur in `PINILimits`. The joined result gives the infima and the simultaneous two-bit path optimum. |
| Direct addition and conversion costs | **M** Karroumi, Richard and Joye (COSADE 2014) study addition on Boolean shares. **V** Note 02 rows 8, 9, 14 and 21 cover Coron, Großschädl and Vadnala (CHES 2014), the FSE prefix approach, Barthe et al. (Eurocrypt 2018) and the bitsliced PINI adders and conversions of Bronchain and Cassiers (TCHES 2022). The hardware table includes Schneider, Moradi and Güneysu (ACNS 2015) and the pipelined HPC2 comparisons of Bache and Güneysu (2022). **D** Operations, bitsliced instructions, random bits and clock cycles use different accounting. The earlier local `twoAdder_vs_carryAdd` and `goubin_comparison` compare direct carry addition. The new intervals compare the compact prefix circuit. |
| Sums and ARX | **V** Jungk, Petri and Stöttinger, *Efficient Side-Channel Protections of ARX Ciphers* (TCHES 2018), supply the recursion and round count according to the local C2b sources. **M** A SPECK round separates word additions by rotations and XOR. The SHA-256 round in FIPS 180-4 §6.2.2 forms `T1` as a sum of five terms including a public constant. **D** Repeated rounds in this model pay for conversion on every round. A run of additions on Boolean inputs can share a single final A2B. A public constant or reuse of an intermediate sharing changes the accounting. The earlier local `sum_threshold` gives the division rule. This pass specializes it to the compact adder and inverts the width dependence. |
| Growth and frontiers | **V** Note 02 rows 12, 13, 16 and §6 compare width-independent exponential B2A costs (Coron 2017, Bettale, Coron and Zeitoun 2018) with polynomial conversion costs, including Schneider, Paglialonga, Oder and Güneysu (PKC 2019). **D** The present growth results keep the sum length explicit and use the local balanced XOR and compact gate formulas. The frontier keeps ties and depends on the listed candidates. |
| Cells, layouts and realizations | **V** Note 03 gives Cassiers and Standaert (2020) on PINI composition and refreshing one input. Note 04 gives the ISW pair schedule, Barthe et al. on parallel refresh and the `opt-refresh` counts. **D** The local predecessors are `MNet.Performs`, the two earlier reviews and the four-share refresh minimum. This pass proves coverage, cost and output preservation for particular circuit compositions. The fixed-core minimum has a width restriction. |

**D** At two shares and width 32, one `compactAdd` costs `(124,15)` and one addition through `oneWordB2A` and `xorRecA2B` costs `(143,18)`. For four Boolean operands the same conversion pair costs `(161,20)` against three direct additions at `(372,45)`. The Goubin return reduces that conversion path to five words with 199 gates. The review guard checks the component costs. The same gate saving cannot arise by repeating the one-addition ARX round three times, by `rounds_iff`.

**D** The search of this project found no earlier external statement of the exact two-bit PINI pair optimum, the thresholds for the nine, fifteen and 48 paths, the one-addition frontier tables, the two uniform growth comparisons or these circuit and tape equivalences. The local predecessors above already establish parts of those results. I have no verified numerical comparison from a paper for the same complete candidate sets.

## How to check

Run each review module separately.

```sh
timeout 150 lake build MaskingTest.Review.P4c.Boundaries
timeout 90 lake build MaskingTest.Review.P4c.Frontier
timeout 90 lake build MaskingTest.Review.P4c.Thresholds
timeout 180 lake build MaskingTest.Review.P4c.Table
```

The two profiler settings used for the slowest file were

```sh
timeout 90 lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIJoined/TwoBitPath.lean
timeout 90 lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=200 Masking/Explore/PINIJoined/TwoBitPath.lean
```

## Deviations from the rules

None.
