# Seventh review of the PINI conversion circuits

## Verdict

**Accept with corrections.** The main Lean statements hold with their declared hypotheses. I found two incorrect descriptions. The SNI failure table includes a valid order at two shares. The interval depth bound can be strict at every output. The right block and split arguments also need qualifications. The review proves first-order SNI for `pairRecB2A` at every width from two shares on.

## Goal

Review the seventh pass through `8522238` in the merged sources at `1118db5`. Library paths below start at `Masking/Explore/PINIConv/`. Report lines refer to `docs/directions/P2.md`. The review checks are in `MaskingTest/Review/P2g/`. Here n counts shares, k counts bits, t is the order and J is `ksRounds k`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | Report 1447 and 1448, failure cells for `piniRecA2B` and `sparseRecA2B` | At n = 2, k > 0 and t = 1 the right size is one. Both conversions have SNI. In `Orders.lean`, `threshold_exception` proves this is the only exception at or above the threshold for positive n and k. `failure` checks the replacement on the entire domain of `direct_tree_orders`. | Replace both failure cells with `n ≤ t ∨ (3 ≤ n ∧ n - n/2 ≤ t)`. Keep the existing positive n and k qualification and open interval. |
| Wrong | `PinTree.lean` 142, `Heights.peak` | The conclusion is a weak inequality. At (2,1), `Depth.lean` proves by kernel reduction that the floor is 9 and the output depths are 12 and 11. Neither attains 9. | “The output peak is at least the lower estimate.” |
| Misleading | `StrongLimit.lean` 50 to 62 and 102, `Direct.RightBlock`, `RightBlock.not_isSNI` | Replacement is at zero input for right sharings of zero. `Block.lean` proves that the two-share dense tree has a right block of size one, uniform output at zero and 1-SNI at every width. The product condition has no distinct indices there. Width zero also makes every observation constant. | “At zero input one may replace the right operand by any sharing of zero while retaining the left operand. With uniform output at zero, 2 ≤ b < n and positive width, such a block precludes SNI at order b and above.” |
| Misleading | Report 1272 to 1274, explanation of `Split.optimal` | `Balanced.lean` proves the unit saving for the sum of the two child costs in `step`. In `Costs.lean`, take f(n) = (n−2)²+1 with natural subtraction. Use g(a,b) = f(a+b) except g(3,1) = 4. The kernel checks `Split.Charge g f`. The child totals at (3,1) and (2,2) are 3 and 2. Both totals including the parent are 7. | “If the two sizes differ by at least two, moving one share to the smaller child saves at least one unit in the sum of the two midpoint subtree costs. The allowance covers the possible increase of the parent charge. The total can tie.” |
| Weak | `MaskLift.lean` 72, `MaskTree.lift_spec`, report 1424 and 1511 | The child contract requires `WellFormed` and `ReadsRands` as well as correctness and PINI. A layout can omit an unused random coordinate. | “For a well-formed d-share A2B with a port for each declared random word, correctness on every tape and PINI at d−1 suffice.” |
| Weak | `PinGrowth.lean` 52, `UnitDepth.masks_ready`, report 1613 | The statement compares the mask depth with the maximum output depth. The text about every output is true by `Heights.output` and `floor_ge`. The review proves this in `ready_at_each`. | “The mask tree finishes before the output peak.” Cite `Heights.output` and `floor_ge` for the stronger sentence in the report. |
| Weak | Report 1562, `MaskingTest/Explore/PINIConv/PairMasks.lean` | Its comparison guard checks the two word savings and the gate increase of the strong circuit. It also checks both cost formulas of the erased circuit. The review checks all eight comparisons. | “PairMasks compares both word savings and the strong circuit's gate increase against piniRecB2A at zero through five shares and widths 0, 1, 3, 4 and 8.” |
| Cosmetic | `UnitCall.lean` 24 and `DepthCall.lean` 27, `of_list`. `PinMerge.lean` 34, `off_stage_succ` | The two private list lemmas have identical statements and proofs. Only `off_stage` uses the successor version. | Expose the existing list lemma as `Depth.peak_of_list`, use it in both modules and make `off_stage_succ` private. |

### Checked and found correct

* The right block proof counts charged wires separately from output requests. The actual dense and sparse merges meet the low-bit, replacement, product and distribution hypotheses.
* All four strict comparisons for each B2A, the coefficients, the price of each refresh and the two separate minima agree with the named programs.
* The depth recurrences bound the actual programs. The two final refresh formulas are exact. The additive depth and tape obstructions quantify over fixed natural coefficients.
* The prefix classification uses n+1 shares. The positive result uses joint matching. The negative proof already contradicts the decoding equations.

### Orders and hypotheses

`cross_wire` requires valid operand lists of equal length, room for all pairs and a run of `iswMulM`. It produces an in-range identifier for every ordered pair of distinct positions. `core_equations` gives the suffix low bits and all off-diagonal wire values for the dense or sparse core. Its wire equality uses a natural identifier. `node_limit` transfers this equality to the actual circuit observation. The right child has uniform output on zero and an independently selectable tape block. The parent also has uniform output on zero. With b = n−⌊n/2⌋ and n ≥ 3, at most b−1 charged wires and one requested output satisfy the total budget b. The contradiction concerns the simulator's input budget. The premises of `Core.sni_limit` exclude the singleton block.

For zero shares or zero width every order works. At positive width the following table uses the actual share count. It combines the known orders with the limit on observing all outputs.

| n | Direct SNI | Direct failure | Open |
| --- | --- | --- | --- |
| 1 | 0 | t ≥ 1 | None |
| 2 | 0, 1 | t ≥ 2 | None |
| 3, 4 | 0, 1 | t ≥ 2 | None |
| 5, 6 | 0, 1 | t ≥ 3 | 2 |
| n ≥ 7 | 0, 1 | t ≥ n−⌊n/2⌋ | 2 ≤ t < n−⌊n/2⌋ |

The premise of `direct_tree_orders` omits (5,2) even at width zero. The full-order theorem and monotonicity settle that width. At t = n−1 the exact condition is n ≤ 2 or k = 0. `direct_orders` also gives every PINI order and SNI at min(1,n−1). The joint result requires total requests at most n−1. A nonempty charged set P requires `Early P.card (O.image Prod.snd)`. The two earlier three-share tests in `MaskingTest/Review/P2f/` and the two new decisions reject (3,1,2), as the theorem predicts.

`eraseRegisters_output` preserves the entire tuple on the same tape. `pairRecA2B_eq` is definitional equality. The unrefreshed interval program preserves each corresponding input bit at position zero on every tape. Hence `pairRecA2B_isSNI_iff` gives exactly n = 0 or k = 0 or t = 0. At positive n and k the five trees in `strong_tree_orders` have SNI exactly at t < n. These are `recA2B`, `xorRecA2B`, `strongSparseA2B`, `strongPairA2B` and `balancedPairA2B`. The upper limit uses correctness, surjectivity and two distinct secrets.

**Review kernel result.** In `PairTwo.lean`, `free_outputs n k` proves `OutputsSimulatable` at order n for the erased B2A with n+1 shares. The registered stage returns the negatives of the first tape block as its tail. For equal Boolean secrets the tail agrees on the same tape. Correctness fixes the remaining output. PINI gives simulation of each proper output selection from the corresponding input positions. `Simulatable.empty_of_dec` removes these inputs by Boolean privacy. Thus `pair_one n k` proves `IsSNI ((pairRecB2A (n+2) k).toGadget (wordInterp k)) 1`. This includes full order at two shares. At three or more shares, output simulation alone leaves mixed requests to check.

### Conversions and prices

* `pairRecB2A` erases the registered B2A. The size proof uses the mark equality. `strongPairB2A` uses the direct base cases at zero and one share. For n ≥ 2 it applies `MaskTree.lift` to `pairRecA2B (n-1) k`. The child has valid outputs and complete ports. Its PINI suffices for simulation of the mask call even when it fails SNI. Both B2As have valid outputs, complete layouts, identity correctness, all-order PINI and order-n probing security at n+1 shares. The lifted B2A has SNI at n−1 for all n, including zero order at n = 0 and 1.
* With p = n(n−1)/2, F = `Direct.pairCount` and H = `Direct.mass`, erasure gives 20J(F(n)+p)+7J(H(n)+n)+2n+3(n−1)+n² gates and 2J(F(n)+p)+(n−1)+p words. At one share this is 7J+3 gates and zero words. The strong version uses zero gates below two shares. Above that boundary its overhead over its own child is 14Jp+(5J+2)n+1+2(d+w) gates with d = n−1 and w = max(0,p−3). The word overhead 3Jp+d+w holds at every n. The coefficients 78 and 5, and 47 and 6, multiply n² times one plus the ceiling logarithm of k.
* Against `piniRecB2A`, the erased circuit costs more gates exactly from one share. It uses more words at n = 2, 3 or n = 4 with k ≤ 3. It uses fewer at n ≥ 5 or n = 4 with k ≥ 4. The counts tie at n ≤ 1. The strong circuit never saves gates and never costs more words. Both of its strict changes start at three shares. It saves J·F(n−1) words. At (4,3) and (4,4) the erased and direct word pairs are (37,36) and (65,66).
* `refresh_price` adds 2p gates and p words to the sparse and interval versions. `Price.full_order_minima` uses `StrongAt (n-1)` within `DirectA`. Its five always eligible candidates are `recA2B`, `xorRecA2B`, `ksCgvA2B`, `cgvA2B` and `strongSparseA2B`. The two direct trees join at n ≤ 2 or k = 0. Compare CGV separately for each cost with sparse when eligible and refreshed sparse otherwise. These are two `IsLeast` statements. They allow different witnesses. The pair programs are outside this candidate list.

### Depth, tape and prefix models

`UnitDepth.Good` validates the prefix trace and tape space. `Back` restricts a successful trace. `Check` bounds the newly emitted gates for accepted runs. `Cert` bounds every gate and puts the output peak in an interval for a fixed input peak and zero random depths. At zero shares a positive input peak is impossible. `Cert.depth` uses peak zero. `Within` compares the full `c.depth (fun _ => 1)` with the recursive endpoints. Unused gates count. The zero and one share A2B endpoints vanish.

The ISW peak rises by n through n+2 for a positive row count. The direct and original bounds use the larger child bound on both sides. The lower increment is (n+2)(J+1). The upper increment including expansion and refresh is 2n+4+(2n+5)J. The B2A bound uses n−1 child shares and allows 2(n−1) extra layers for recombination. Erasure takes the maximum of heights with registers acting as aliases. `Heights.Track` preserves old heights and bounds. `Path` follows the same share index. The interval recurrence takes the smaller lower bound and larger upper bound with increments n+3+J(n+2) and n+4+J(n+4). It covers unequal child sizes.

For n ≥ 2 let d be the interval gate maximum and U its output peak. `after_refresh` gives max(d,U+n−1). The balanced refresh folds the n−1 incident masks in depth ⌈log₂(n−1)⌉ and then combines the data by one XOR. The internal product rows keep their serial folds. `FoldTree.secure` uses m+1 shares for m > 0 and order m. A free row permits matching the total and the requested outputs while keeping the incident masks of charged rows. The balanced variant has the same gate and word totals. Its depth is max(d,U+1), at most d+1. The strict comparison in report 1616 to 1618 retains the unused-gate maximum.

`all_growth` gives nJ through 38nJ for n ≥ 2 for the four original and direct A2Bs, the direct B2A and the three interval A2Bs. Both new B2As lie outside that list. For each pair of natural coefficients c,d, `all_obstruction` chooses one pair n,k for which every one of the eight depths exceeds c·clog₂(n)·(clog₂(k)+1)+d·n. The stated witness uses h = 4c+d+1, n = 2^(2h), k = 2^n+1. It changes both parameters.

`RoundTape.Slots` has Jp entries. `charges` counts 3Jp and 2Jp at a merge. `trees` proves lower bounds on the declared tape lengths of the three real A2Bs. `root` assumes a sufficient charge at every positive split of `Split.Attains`. For each c,d the witness for `collision` forces every assignment into at most c·n²+d·n·(clog₂(k)+1) ports to repeat a port within the designated root slots. This is a counting obstruction to injectivity. The separate `OnePort` experiment collapses all random coordinates on three specific programs.

`storesPrefixes_of_small` uses completeness, correct A2B and order-n PINI at n+1 shares. It chooses raw shares and zero for early rows and the actual outputs at the last prefix. A single tape permutation suffices. For n ≥ 2 and k ≥ 2, `Grid.node` uses a positive left child, at least two right shares, both child contracts, the stated tape size and a right zero-output witness. `Fixed.Pass` and `Fixed.Check` track equal evaluations over extensions with matching fresh ports. Every wire on the grid depends on at most one variable. The crossing prefix has four-corner XOR equal to two. `Grid.excludes` uses only decoding from `StoresPrefixes`. The two exact domains n ≤ 1 or k ≤ 1 agree with this proof.

### Tests and proof hygiene

All twelve original modules passed with 85 seconds per module. Times include startup. Each kernel example elaborates a proof. Guards and printed tables use compiled evaluation.

| Module | Seconds | Evidence |
| --- | --- | --- |
| `EightCosts` | 31.9 | Guard on six actual circuit costs at eight shares and widths 32 and 64. |
| `EightMasks` | 2.5 | Kernel reduction of the remaining four B2A cost pairs after rewriting. |
| `FoldTree` | 5.9 | Balanced conversion correctness and both decisions for two shares at widths 0, 1 and 2. Refresh depth for m from 1 to 9. Printed interval depths. |
| `OnePort` | 3.7 | The nine single-word remappings pass correctness and fail first-order PINI. |
| `PairMasks` | 7.4 | Correctness, PINI and SNI of the erased B2A at widths 0 and 1 and of the strong B2A at widths 0, 1 and 2. Partial comparison guards as above. |
| `PrefixDomain` | 2.2 | Kernel examples of both prefix domains, the grid values and interval SNI failure. |
| `SeventhCosts` | 5.7 | Printed eight cost pairs at each of six points and seven depths at each of six small points. The printed entries match the tables. |
| `StrongOrder` | 5.7 | Kernel rejection at three shares and every positive width. Guards on the interval, refreshed and original programs. Earlier `Joint.lean` covers both two-share direct trees through width three. |
| `ThreeDense`, `ThreeSparse` | 13.9, 15.0 | Each guard rejects order two at width one. The 12 words and three input shares give 2^15 assignments. |
| `ThreeDepth` | 32.9 | Eight kernel examples at (3,4) via `tableDepth_eq`. |
| `UnitExamples` | 4.1 | Eight kernel examples at (2,1), guards on both direct tape lengths and the three interval depth bounds. |

The coordinator's cost and decision values agree with the results I checked. The width-two time concern differs between the two B2As. The original `PairMasks` already checks all three decisions for `strongPairB2A 2 2`. A separate run of `#guard fastIsSNI (pairRecB2A 2 2) 1` accepted in 68.1 seconds under a 90 second limit. The erased circuit has six random words there, giving 65,536 input and tape assignments. The retained test uses the general kernel proof for that case. I did not enumerate its width-two correctness or PINI separately.

`Costs.lean` compares all eight strict conditions and both cost formulas with the circuit fields at n = 0 through 6 and k in {0,1,2,3,4,5,8}. It compares the two final refresh counts at the same 49 points and the filtered family minima at 25 points. These are compiled checks. The split example, the block witness, order identities, output independence, first-order SNI, output profile and per-position mask bound are kernel proofs. All five retained modules built separately in under 15 seconds each with default limits.

The ten edits to earlier library modules change comments only. The earlier split counterexample now appears with the missing slope hypotheses. The report and comments now state the total budget, the zero-probe distinction for `Early`, the first-order share minimum, the two CGV comparisons, the nonlinear adder increment and the exact meaning of `Depth.Cert`. The other edits explain the two-share output argument and the scope of the cost recurrences. The former substantive findings have been applied. The child-total qualification above concerns the new explanation.

Separate elaborations of `StrongLimit`, `DirectLimit`, `MaskLift`, `UnitTrace`, `PinMerge`, `PinGrowth` and `PrefixNode` took 2.3 to 5.5 seconds each. The largest observed reductions are the depth examples. I found no original test over 60 seconds and no naming issue affecting a contract. The distinction between `Depth.Cert` and `UnitDepth.Cert` matters. One gives equality and one gives an interval. The two `of_list` proofs do the same work.

### Earlier results

The evidence letters in this subsection are the local research notes' ratings for their sources. I read no paper during this review. Published operation counts, circuit sizes, declared words and hardware cycles use separate measures.

* Note 02 §§2, 6 and 12 records Coron, Großschädl and Vadnala 2014 at O(n²k) for both directions, including B2A by adding converted masks and recombining (V through SPOG19). The original probing proofs use at least 2t+1 shares (S). The concrete local `cgvA2B` has n−1 full-size additions, cubic cost at fixed width and an SNI proof. Coron, Großschädl, Tibouchi and Vadnala 2015 use a logarithmic first-order prefix addition and three words (S). The interval and lifted programs here have explicit word layouts and pair charges.
* Rows 12 and 13 report Coron 2017 and Bettale, Coron and Zeitoun 2018 with full-order SNI. Their operation formulas are 14·2^n−12n−21 for n ≥ 2 and 10·2^n−6n−13 for n ≥ 1 (S). The BCZ word recurrence gives 3·2^(n−1)−n−2 (D in the note). CheckMasks covers generic SNI of these B2As. HOME checks probing security (V, §4). The local B2As trade width dependence for quadratic growth in n.
* Rows 14, 16 and 17 report the cubic SNI A2B and NI adders of BBE+18, the O(n² log k) prime-modulus SNI conversions of SPOG19 and the separate SNI `SecB2A_q` with (9kn²+5kn)/2−2n−3k operations and O(kn²) words (V). The latter covers powers of two. This pass proves costs and simulation for two particular programs over words modulo 2^k.
* Rows 20 to 22 give the table A2B of Coron, Gérard, Montoya and Zeitoun 2022 at O(n²k) with probing security (S), the bitsliced PINI conversions of Bronchain and Cassiers 2022 (S and A) and D'Anvers 2023 with one-hot SNI A2B (V). D'Anvers reports 96 and 192 random 32-bit words at orders two and three. The two refreshed interval implementations declare 43 and 86 at the corresponding share counts. Hardware PINI and explicit delays also occur in Bache and Güneysu 2022 and Liu et al. 2024 (note 02 §3, V and A). Unit depth here measures word gates after erasure.
* Note 03 §2.2 records the identity wiring separation of PINI from SNI in Cassiers and Standaert 2020 and the three-share refresh separation of NI from SNI at order two. The local `refreshMasks_three_isPINI_outputsFree_not_isSNI` also rules out inferring full SNI from PINI and free outputs alone. The library proves failure of first-order SNI for `secAdd` and `secAddRipple` for n,k ≥ 1. The original Goubin conversions and `ksA2B` fail first-order NI at k ≥ 2. The `evenB2A` and `thirteen` examples separate PINI and SNI for conversions. The Hutter and Tunstall issues in note 02 row 11 concern prior probing claims (S). The direct trees here have all-order PINI and a mixed-request obstruction despite all proper output projections being free.
* The search of this project found no earlier matching classification of these direct and interval orders, exact pair prices and filtered minima, per-program unit depth bounds and refresh comparisons, root-slot obstruction or prefix domains. The earlier registered interval programs, the local erasure theorem and the sixth review's finite decisions precede this pass. This comparison establishes no priority.

## Improvements

1. State the direct failure region beside the positive orders and cover (2,1,1) explicitly. Restrict the remaining direct question to 2 ≤ t < n−⌊n/2⌋ at positive width.
2. Include the output projection and first-order SNI results for the erased B2A. Separate the remaining mixed requests at three or more shares from the two-share case.
3. State the per-position mask bound, distinguish the peak from attainment and retain all eight comparison guards at the singleton and four-share boundaries.

## Not examined

I relied on the coordinator's build, declaration comparison and trust audit. I did not measure individual heartbeat margins, recheck every private proof or inspect external papers. I did not run the three-share width-two SNI enumeration or large depth evaluations.

## Not done and open points

**Not proved** here are the intermediate direct orders above, full-order SNI of the erased B2A for general n ≥ 3 at positive width, exact depth recurrences for every split, an unconditional tape obstruction for all PINI conversions and possible secure reuse within the designated root slots. The width-two erased B2A decision exceeded 60 seconds. The shorter retained proof covers it at every width.

## Sources

* V. Project `README.md`, `docs/research/README.md`, `docs/proofs/REPORT.md`, the seventh-pass section of `docs/directions/P2.md`, the twelve named tests and the five review modules. Local texts include `TreeOrders`, `StrongCosts`, `PairB2A`, `MaskPrice` and `Balanced`.
* D. Comparison with the named Lean contracts, the sixth review and comment changes. Counterexamples, guards and proofs in the review modules. The literature discussion uses notes 02 §§2 to 4, 6 to 8, 12 and 14 and 03 §§1 and 2. No external source receives a V rating from this review.
* M. No literature statement from memory.

## How to check

Run each command separately.

```sh
timeout 85 lake build MaskingTest.Review.P2g.Orders
timeout 85 lake build MaskingTest.Review.P2g.Block
timeout 85 lake build MaskingTest.Review.P2g.PairTwo
timeout 85 lake build MaskingTest.Review.P2g.Costs
timeout 85 lake build MaskingTest.Review.P2g.Depth
timeout 85 lake env lean MaskingTest/Explore/PINIConv/EightCosts.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/EightMasks.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/FoldTree.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/OnePort.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/PairMasks.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/PrefixDomain.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/SeventhCosts.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/StrongOrder.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/ThreeDense.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/ThreeDepth.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/ThreeSparse.lean
timeout 85 lake env lean MaskingTest/Explore/PINIConv/UnitExamples.lean
```

## Deviations from the rules

None.
