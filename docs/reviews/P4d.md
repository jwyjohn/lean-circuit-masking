# Fourth review of joined conversion results

## Verdict

Accept with corrections. I found no false main Lean theorem or incorrect
numeric endpoint. The short modular description omits its range. The
gate comparison needs the name of the admissible Goubin variant. The
return savings compare two minima and require at least two shares for
strict improvement. Some open items have proofs in the merged tree.
The registered stage results give exact serial budgets. The report
explicitly leaves the depth of a compiled network open.

## Goal

Review the fourth pass from `ad5f6e4` through `d69d02e` and check its
three reference tables against the merged results through `e257e6a`.
Line numbers refer to `docs/directions/P4.md`. The library files are in
`Masking/Explore/PINIJoined/`. Original tests are in
`MaskingTest/Explore/PINIJoined/`. Review tests are in
`MaskingTest/Review/P4d/`. Write `M = 2^k`, `R = ksRounds k`,
`h = Nat.clog 2 n`, and `m` for the number of additions.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed text |
| --- | --- | --- | --- |
| Misleading | `P4.md` 694 and `Modulus.lean` comments on `FromResidues`, `AddsResidues`, `word_modulus`, `registered_modulus` | For `n=2,k=3,q=5`, two all-zero operands each convert to 3 and the final XOR is 1. This meets the outer hypotheses of both bundles. Lines 906 to 912 give the extra premise. `ResiduePaths.lean` proves the exact condition. | “The predicates test inputs with every arithmetic share below `q`. For `0 < q` and `2*q ≤ 2^k`, both conversions give residues below `q` and each composition computes the natural sum modulo `q` on every tape. The security and reverse existence tests use their own hypotheses.” |
| Misleading | `P4.md` 734 to 738 and `GateCandidates.lean` `gate_candidate_widths` | `5*k+5` is shared by two circuits. For `k ≥ 2`, `goubinA2B_not_isPINI` excludes the original circuit. The comparison theorem relates numbers. The example in `Choices.lean` verifies the distinction. | “The order-one SNI circuit `goubinA2BOneRand` ties the selected endpoint exactly for `4 ≤ k ≤ 7`. The seven-gate SNI witness is `goubinB2AOneRand`.” |
| Misleading | `P4.md` 759 to 762 and `GeneralWidths.lean` `general_gains` | `sparse_gap` compares `xorRecA2B` with `sparseRecA2B`. For `n=2,k=8` their costs are `(79,10)` and `(76,9)`. The refreshed sparse choice costs `(78,10)`. At one share and one addition both family minima are `(1,0)`. | “The minimizing return changes from `xorRecA2B` to `sparseRecA2B`, saving `2F+T` gates and `F` words. Each of the `m+1` inputs contributes the difference of the respective B2A minima. Both total savings are positive exactly for `n ≥ 2`.” |
| Misleading in the merged tree | `P4.md` 1009, 1022 to 1030, status of the balanced width question and pending work | These entries date from `d69d02e`. The merged tree contains `recA2BQ_width_iff`, `robustRecA2BQ_width_iff`, both decoder tests, `robustToWord`, the four modular tape minima, `jointTwo_minima` and the registered direct comparisons. | Replace the open cell by “The balanced natural criterion equals the fold criterion. For word equality it is `n ≤ 1 ∨ 2*q ≤ M ∨ M ∣ q`.” Move the two completed entries to the corresponding tables. Label the remaining status “As of this revision”. |
| Weak | `P4.md` 764, 976 and `GeneralWidths.lean` `general_savings` | The surrounding section and rows 689 and 975 identify the 36 paths. Read alone, the strict-saving sentence omits the family. The expanded two-share comparison gives different winners. | “Among the 36 paths the pair `prefixB`, `sparseRecA2B` realizes every strict saving over the compact sum, separately for gates and words.” |
| Weak | `P4.md` 996, 997, 1017 and `RegisteredPaths.lean` `Budget.stages` | The definition and lines 840 to 855, 925 to 929 and 1042 to 1044 distinguish a serial budget from a compiled depth. The stand-alone rows say “stages” or “exact counts”. | Use “serial stage budget” for this coordinate in each row. Add “Depth counts register gates along a path in one execution with stable data and tape.” |
| Weak | `P4.md` 1016 and `Modulus.lean` `word_modulus` | The row correctly qualifies the citation by `q ∤ M`. Its forward claim also covers dividing moduli, including 1. `residue_costs` supplies only counts. | “For all moduli use `recA2BQ_isPINI`, `addQ_isPINI` and PINI composition. Under the spare-bit assumption use `recA2BQ_toNat`, `addQ_correct` and `addsResidues_of_cells`. For nondividing fitting moduli use `word_modulus`.” |
| Weak | `P4.md` 1076 to 1088, `Endpoints.lean`, `Stages.lean`, `Residues.lean` | `Endpoints` tests the refreshed cost formula even at width three. `Stages` samples two of four pairs for three coordinates, and tests the one-word inequalities on formulas. `Residues` runs both models but checks closed counts only for the ordinary path. | “The endpoint guard compares the refreshed candidate at widths 3 to 66. Two general registered pairs have direct gate, register and word checks. The serial thresholds use formulas through 100. Both modular networks run on small inputs. The count guard in `Residues` covers the ordinary path.” |
| Cosmetic | `RegisterCounts.lean` `registered_accounts`, `GeneralPaths.lean` `compact_node` | The six equalities concern three distinct circuits. The compact identity omits the dense node's final constant, which occurs in `Direct.gates_eq`. | “Gate and word counts of the direct adder and the two recursive conversions.” For `compact_node` use “Express the large compact branch in pairs and shares. Adding one gives the dense node cost.” |

### Checked and found correct

#### Gate and tape minima

`IsSNIA2B` and `IsSNIB2A` specialize `IsSNIImpl`. The PINI predicates
use the same two-share unary word signature, well-formed outputs,
identity on decoded inputs and order one. Completeness is unnecessary
for these competitors. `minCost` takes an infimum in `ℕ∞`.
`LeastWords` uses an attained minimum in `ℕ`. The gate search permits
arbitrary tape lengths. The two coordinates can have different witnesses.

| Width | PINI gates A2B, B2A | SNI gates A2B, B2A | Least words PINI, SNI in either direction | Evidence |
| --- | --- | --- | --- | --- |
| 0 | 0, 0 | 0, 0 | 0, 0 | `a2bWires` on a singleton word space, kernel decision for SNI |
| 1 | 0, 0 | 2, 2 | 0, 1 | `gate_minima_small`, `sni_gate_minima_one`, `addRefreshTwo` |
| 2 | 4, 4 | 4, 4 | 1, 1 | `gate_minima_two_joined`, `sni_gate_minima_two` |
| 3 | 5 to 15, 5 to 7 | 5 to 17, 5 to 7 | 1, 1 | `fifteen`, its input refresh and the seven-gate witness |
| ≥ 4 | 5 to U, 5 to 7 | 5 to U, 5 to 7 | 1, 1 | `U = A2BCostAlt.Reuse.gates k + 2`, `refreshed_reuse_cell` |

At one bit, changing a single share with the zero tape changes the
decoded result. Some output must change. Well-formedness identifies its
wire. Trace congruence forces that input into its support. SNI makes
the output marginal independent of the inputs, so a tape permutation
must be able to match its value. This forces a random source into
the support. With at most one gate the two changed outputs require
one gate to have three distinct sources. Its support has size at
most two. The encodings coincide, so this proves both lower bounds.

At larger widths the SNI lower bounds follow by PINI inclusion.
`gateUpper` has an endpoint interpretation only from width three.
Its two values there are 15 and 17. From four the refreshed shared
product supplies both bounds. Its costs are `(2,1)` through width one
and `(U,2)` thereafter. The PINI cell holds at every order. The
order-one SNI proof uses `refresh_secure_a2b_isSNI`. I checked the
three strict prefix comparisons, the equality window of the linear
candidate, the two sparse counts and all cells of lines 719 to 725.
The large-width results are intervals.

#### Choice sets, lengths and widths

* `Price.DirectB` includes BCZ, Coron, `ksB2A`, `recB2A`,
  `xorRecB2A` and `piniRecB2A`. `GeneralOutput` includes
  `recA2B`, `xorRecA2B`, `ksCgvA2B`, `piniRecA2B`,
  `sparseRecA2B` and `strongSparseA2B`. Each operand uses a fresh
  copy of one fixed B2A. `general_circuits` gives `ConversionUse`
  and `Performs`, including a `CircuitFor` at the given order.
  `general_minima` and `general_adder_minima` minimize each resource
  separately. `general_witnesses` fixes two inputs before quantifying
  over orders. The network is PINI at all orders. Input probing privacy
  requires `t < n`, impossible at zero shares and only order zero at
  one share. At width zero all words coincide.
* `compact_vs_general` is strict in each resource exactly at `n ≥ 2`.
  At `n ≤ 1` both families and the direct sum cost `(m*n,0)`.
  At `m=0` the conversion path still pays for a round trip.
  `Available` in `Combined.lean` concerns one addition and the older
  eight inputs by six outputs from `TwoB ∨ InputChoice` and
  `TwoA ∨ OutputChoice`. It adds `carryAdd`, `ksPiniAdd` and
  `compactAdd`. `full_frontier` preserves nondominated cost pairs
  using those three and `twoWordCost`, `twoGateCost`. Equal costs
  can coincide. The theorem does not enumerate circuit identities
  or cover the expanded table. Lines 1038 to 1053 correctly limit
  optimality to the stated families.
* At two shares and width 8, the actual compact circuit costs
  `(76,9)`. The 36-path minimum is `(98,13)`. In the expanded test
  `OU` costs `(59,4)` and `OG` costs `(61,3)`. A guard checks every
  one of the nine inputs by eleven returns. None attains `(59,3)`.
  Both of these paths beat the compact circuit in both resources.
  The report gives separate witnesses at 816 and 1051 to 1053.
* All six thresholds are executable. `gateStart` and `wordStart`
  invert strict per-addition margins with `firstWidth`. Use
  `min (bczGates n) (coronGates n)+1` and `bczRand n` for the fixed
  input. The least lengths use division rounded down plus one.
  `general_lengths` and `general_exists_saving_iff` impose `n ≥ 2`
  and positive margins. At `n=2,k=1` both length functions return 1
  by natural division by zero and no length wins.
* `tree_steps_lt` makes the two slopes positive at `n,m ≥ 2`.
  The sparse and XOR slopes agree. `general_fixed_length_widths`
  includes the leaf and short-sum exclusions. Subtracting one from
  the positive constant gives the weak comparison. At `n=m=2`,
  words tie at width four and win strictly at six. `changed_winner`
  starts at the new strict cutoff. `comparison_changes` starts at
  the new match cutoff. Both end before the old strict cutoff.
  `no_uniform_share_threshold` gives one choice above both requested
  cutoffs for every `m ≥ 2`. `rounds_iff` multiplies the same
  one-addition difference by a positive round count. A selector
  `ℕ → Fin r` requires a nonempty key index type even at zero rounds.

The pairs below give gates then words. I evaluated the public functions
and checked both sides of each length boundary with the real counts.
The four strict width pairs agree with lines 798 to 801. The original
guards also check the four- and sixteen-operand columns.

| Shares | Width for some length | Least additions at width 32 | First strict width for two additions | First match width for two additions |
| --- | --- | --- | --- | --- |
| 2 | 2, 2 | 2, 2 | 4, 6 | 4, 4 |
| 3 | 2, 2 | 2, 2 | 10, 10 | 10, 10 |
| 4 | 2, 4 | 2, 2 | 18, 18 | 18, 18 |
| 8 | 18, 18 | 17, 23 | 8796093022210, 2147483650 | 8796093022210, 2147483650 |

#### Registered networks

`RegisteredSum` describes one composed gadget with independent
tapes. `robustAdder` composes the parallel input conversions, the
share-wise addition with `pairIdx`, and the return. `robustAdderExt`
uses two `compExt` operations and a `parExt`. Marked input sources
connect to extended observations across both interfaces. The proof
uses the real `glitchExt` of each conversion. In the middle each gate
reads just the two operands at one share index. The theorem
`addGadget_isRobustPINI` covers every marking, including all false.
The middle cell contributes `n` gates and zero registers and words.

`Budget` is an account. It contains no circuit or validity proof.
`registeredBudget` counts both input copies and the return in size,
registers and random words. It counts just one input depth plus the
return depth. The gadget type has no program depth. For direct wiring
of the given programs without added registers, the sum bounds the
depth from above by a path argument (D). Each path visits at most one
input copy, crosses an unregistered addition and traverses at most one
return. Each portion is bounded by its own maximum over gates. A
maximum can occur away from a connected output. Equality for an
emitted circuit needs a path attaining both maxima or a separate
depth proof. Neither `RegisteredSum` nor `DirectSavings` states a
bound for an arbitrary realization.

The kernel proof `serial_budget` in `Choices.lean` gives zero at zero
shares and `(2*h+1)*(2*R+2)+1` otherwise for all four general pairs.
All four resources tie at zero. At one share only words tie.
The direct adder saves gates, registers and serial stages for positive
`n` and words from two. For the two specialized pairs I checked the
small-width budgets `(26,6,4,2)` and `(30,8,2,3)`, the formulas at
`k ≥ 2` and each strict set in lines 861 and 862. In particular, the
one-word input path costs six words from width two. The direct adder
beats it in words only for widths 2 through 5.

`registered_accounts` covers all sizes. `register_differences` assumes
at least two shares, including small widths. Its eight additive
equalities retain the signs of both mask differences. I checked the
short-leaf delay, the two outer delays, the shifted mask tree on
`n-1` leaves and the pair coefficients in rows 892 to 896.
`Factors` takes separate limits. The growing-width case fixes
`n ≥ 2`. The growing-share adder ratios require `k ≥ 2`. Below
that the gate ratio tends to infinity and the compact tape is empty.
The recursive path uses two inputs, a linear middle term and one
sparse return in the denominator. For example its word factors are
`(8R+1)/(12R+1)` and `(6F+4Q)/(6F'+6Q+3F)` with the report's pair
counts. All five pairs of limits agree.

#### Modular paths

* `FromResidues` and `AddsResidues` compare natural remainders on
  canonical shares. `addsResidues_of_cells` uses positivity of `q`
  and the forward equations to get `ResidueOperands`. The right
  side adds the two natural sums before reduction. The adder
  consumes the two reduced XOR values.
* `word_modulus` assumes `0 < q ≤ M` and `q ∤ M`. These imply
  positive width and `q > 1`. All five PINI conclusions hold on
  unrestricted inputs. Forward correctness, addition, the composition
  and round trips are under `2*q ≤ M`. The residue-tape return has
  `Converts` and full SNI. Native `modAdd` implements addition in
  `ZMod q`. A complete well-formed word B2A satisfying `CorrectB2AQ`
  and PINI exists exactly for `n ≤ 1 ∨ t=0` in this nondividing case.
  The cost implication also needs `n ≥ 2` and the spare bit.
* `registered_modulus` assumes `1 < q ≤ M`. The three robust PINI
  claims use `compExt` and the actual register boundaries. The
  adder criterion is `n=0 ∨ 2*q≤M ∨ q=M`. The sufficient condition
  for both forward values and the sum is `2*q≤M`. For `n ≥ 2` and
  `t ≥ 1` the change tests require `q ∣ p*M` for fitting
  `p>1`, or `q ∣ M` for word addition and XOR. These tests require
  complete circuits, genuine register tags, fixed uniform words
  and the conditional output sum of `Preserves`. They impose no
  canonical-output law.
* The review theorem `residue_paths_iff` proves, for both actual
  compositions and every positive modulus, that `AddsResidues`
  holds exactly for `n=0 ∨ k=0 ∨ 2*q≤M ∨ q=M`. Sufficiency uses
  both tree equations and the adder criterion. For positive width
  and share count, the inputs `M-1,1` rule out `q>M`. In the open
  gap `M/2 < q < M`, the only inputs to the sign test giving
  `q-1` and 0 are `q-1` and `q`, respectively. Fix the same tape
  in both input copies and call their decoded function on a single
  occupied share `f`. Pair `i` and its successor modulo `q` with
  `q-1-i`. Correctness forces
  `f ((i+1)%q) = f i + 1` in the word ring. After `q` steps this
  would give `q=0` in that ring. The contradiction needs no
  correctness assumption on the individual forward conversions.
* `residue_costs` is independent of `q` for `n,k ≥ 2`. Its two
  strict inequalities compare word gates and tapes with `n` native
  modular additions and zero random values. The signatures and output
  encodings differ. `registered_residue_costs` has no size or value
  premise. The two parallel conversions contribute two delay counts
  to gates and registers. The serial budget is zero at zero shares
  and `(h+1)*(4R+6)` otherwise.

### Reference table checks

These checks compare the text and the label with the statements.
“Open” refers to what the cited results leave unresolved in the
reviewed tree.

| Lines | Label | Evidence and scope of the open column |
| --- | --- | --- |
| 952, 954 | Exact | `isLeast_card_isPINI_b2a` and its A2B counterpart use nonempty finite gadget tapes at full order. The two-share SNI values are `M`. Internal circuit realization and gate minima are separate. |
| 955, 956 | Exact | `isLeast_card_isPINI_one_a2b` requires `2 ≤ k ≤ n`. The two width-two minima use `t<n`. The four-share width-three values are 8 and 16 at order two. Other intermediate cases remain outside the rows. |
| 958, 959 | Lower bound | `mul_le_randCount_of_isPINI_b2a`, its A2B version and `blocks_le_randCount_of_isPINI` give the stated bit and grouping bounds. The intervals use positive width and leave attainment open. |
| 961 to 964 | Exact, lower bound, upper bound | `two_share_costs` and the gate table above agree. The intervals leave the larger-width minima open. |
| 969, 970 | Exact | The `Price` statements minimize each of the named finite families. The width ratio limit uses fixed `n ≥ 2`. The compact gains over carry start at widths 8 and 13. No unrestricted ratios or adder optima follow. |
| 971, 972 | Upper bound, exact | `compactAdd_save_words` gives witnesses. `compactAfter_four_minimum` optimizes over complete well-formed 3-SNI XOR refreshes of the fixed core. Other cores remain open. |
| 973 to 978 | Exact | `twoBitSum_minimum` gives a joint witness among admissible pairs. The small frontier includes the direct choices. The remaining rows use the specified menus and ARX structure. Other lengths, families and reuse of state remain separate questions. |
| 989 to 991 | Lower bound, exact | General one-register lower bounds apply at order one. The two-share lower bounds and minima use positive order and explicit marks. The four-bit result is B2A only. The exchange restrictions do not settle unrestricted higher widths. |
| 992 to 995 | Exact, upper bound, exact | `hpc2Word_cost` and `robustKsAdd_cost` have positive-share depths 2 and `2R+2`. The recursive bounds are `38,20,2` and `78,47,5`. Both comparisons with full nodes have the stated strict sets. Optimal growth remains open. |
| 996 to 998 | Exact | The three sets of comparisons and limits agree for network accounts. Single-circuit depth and optimal ratios remain outside them. |
| 1009 to 1012 | Exact except 1011 upper bound | The adder and fold domains and ordinary tree bounds match. The fitting privacy criterion has at least two shares. The balanced width question is settled in the merged tree. The input guarantees do not cover every distribution. |
| 1013 to 1015 | Exact, lower bound, exact | `exists_pini_b2aQ_all_iff` includes the small share counts and order zero. The SNI count assumes fitting residues here. The residue source permits canonical outputs. Neither source gives a general gate optimum. |
| 1016 to 1020 | Exact except 1020 upper bound | The forward, registered and change predicates have the scopes above. `toWord_le` gives coefficients 65 and 14. Common-basis minima and stronger output requirements remain open. |

### Evidence and proof hygiene

* `Choices.lean` has kernel proofs for the Goubin distinction, the
  equality between component counts and `convAdder`, and the serial
  budget. Its guards evaluate actual component counts, the width
  and length tests, all four registered pairs for `n,k=0..3` and
  the three modular registered counts at `n=0..3,k=1..3,q=3`.
  The latter use `Stage.indexedCircuit_eq`. `ResiduePaths.lean`
  consists of kernel proofs. It imports the review proof of the
  full registered tree equation. I checked `residue_paths_iff` and
  `serial_budget` with `#print axioms`. They use only `propext`,
  `Classical.choice` and `Quot.sound`.
* `GeneralPaths` checks the 36 pairs on the eight stated widths,
  comparison changes on eleven widths, both sides of the weak and
  strict cutoffs, and the selected counts. The large widths use
  arithmetic formulas. `Paths` uses the BCZ input for its marginal
  check. `Choices` uses the minimum including Coron. `CostTable`
  guards the expanded winners using real cells through four shares
  and formulas at eight. `Residues` checks all 81 operand pairs on
  two tape assignments in each model. `References` resolves 165
  distinct names. It does not test the prose or labels.
* Single-thread elaboration in seconds took 2.9 for `Endpoints`,
  6.6 for `GeneralPaths`, 4.1 for `References`, 3.0 for `Residues`,
  5.6 for `Stages`, 3.5 for `CostTable` and 2.5 for `Paths`.
  The review modules built in 6.5 and 8.1 s. A direct evaluation
  using the full network values exceeded the review time limit.
  The final guard uses the proved component equation. The profiles
  of `StrongGates`, `GateCandidates`, `RegisterLimits`,
  `RegisteredPaths` and `GeneralWidths` each took under six seconds.
  I saw no near-limit kernel decision or naming problem.
* In the seven edited library files the earlier public statements
  remain intact. `BestPaths` changes a proof. `CompactProof`,
  `JoinedGates`, `Layout` and `PathGrowth` change comments.
  `Combined` adds the family and frontier proof. `FixedLength`
  imports `DirectBounds`, removes the private `split_bound` and
  `step_bounds`, uses public sums and adds threshold results.
  The earlier review modules `Frontier` and `Thresholds` contain
  predecessors of the promoted results.
* The merged `Pipeline.Interval.short` equals `shortLeaves`.
  `countsA` and `countsB` now cover much of the tree arithmetic.
  `rounds_top` and the private `PINIModQ/Factors.lean` lemma
  `roundsLimit` have the same statement. `sparse_affine` has only
  local uses. `firstWidth_tree` and `compact_node` serve multiple
  modules. I found no need to change the public interface.

## Improvements

1. Include the exact network domain from `residue_paths_iff` in the
   modular comparison. It settles the open correctness item at 1045.
2. Connect a compiled register program to the composed observations.
   Prove its maximum gate depth and state the timing assumptions for
   inputs and random words.
3. Give the expanded comparison an explicit family predicate and a
   frontier theorem. Include both coordinates of each reported witness.

## Not examined

I did not repeat the coordinator's mechanical checks, profile every
declaration, compute large program depths, build eight-share cubic
circuits or inspect physical timing. I did not open external papers.

## Not done and open points

Exact unrestricted gate minima from width three, optimality over all
adders, the complete expanded frontier and an exact compiled depth
are **not proved** here. I found no discrepancy with the supplied
evaluation results. The review uses the specified merged snapshot.

## Sources

* **V**. The fourth pass of `docs/directions/P4.md`, the eight new
  library modules, the seven earlier file changes, the named tests
  and the sections on thresholds and earlier work in
  `docs/reviews/P4c.md`. Earlier local results include the two-bit
  witnesses, five-gate lower bounds, conversion prices and comparisons
  with the carry adder. The joined results add the one-bit SNI proof,
  the family comparisons and the combined statements.
* **V**. Local `docs/research/README.md`, sections 1 to 3 and 7 of
  `02-conversion-algorithms.md` and the cost and source entries in
  `docs/directions/C2b.md`. Evidence grades in those files concern
  the papers. The comparisons below are local derivations.
* **D**. Note 02 rows 1 to 5 and 19 cover Goubin's seven B2A
  operations (five XOR, two subtractions) and `5k+5` A2B operations
  for positive width, and the table techniques of Coron and
  Tchulkine, Neiße and Pulkus, Debraize and the later corrections.
  A lookup gate uses a different signature. Row 9 gives Coron,
  Großschädl, Tibouchi and Vadnala on logarithmic A2B and addition.
  The three-word estimate has search-level evidence. The local
  prefix implementation has `28R-3` gates before refresh and
  `28R-1` after refresh. The notes do not establish that exact count
  for the published algorithm. These precedents leave the stated
  PINI and SNI minima and the refreshed shared-product comparison
  unaddressed in the material reviewed.
* **M**. Karroumi, Richard and Joye studied direct addition on
  Boolean masks as an alternative to converting the operands and
  returning to Boolean form. **D**. Rows 8, 9, 12 to 14, 21 and 24
  cover the CGV conversions, the prefix alternative, Coron and BCZ
  width-independent operation counts, Barthe et al. on modular
  addition, Bronchain and Cassiers on bitsliced PINI and Wang et al.
  on randomness generation for addition. The ARX source entries
  also cite Jungk, Petri and Stöttinger for the prefix recurrence.
  Here the two-share path through seven-gate inputs and a linear
  return costs `5k+21` gates and three words for positive width.
  The local `twoAdder_vs_carryAdd` and `goubin_comparison` already
  compare paths with carry addition. The search of this project
  found no earlier matching 36-pair cutoffs, tie intervals or
  48-pair frontier in the reviewed sources.
* **D**. Hardware comparisons in note 02 include Schneider, Moradi
  and Güneysu on threshold adders, Bache and Güneysu on pipelined
  HPC2 adders, Liu et al. on A2B, Shahmirzadi and Hutter on B2A
  and Norga et al. on X2X. Modular conversion precedents include
  Schneider, Paglialonga, Oder and Güneysu and the change of modulus
  of Coron, Gérard, Trannoy and Zeitoun. The reviewed notes give
  no equivalent serial budgets, exact two-parameter cost comparisons
  or word-source feasibility bundles. Cycles, bits and native modular
  operations each require their own cost model.

## How to check

```sh
timeout 100 lake build MaskingTest.Review.P5c.Domains
timeout 100 lake build MaskingTest.Review.P4d.ResiduePaths
timeout 100 lake build MaskingTest.Review.P4d.Choices
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/Endpoints.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/GeneralPaths.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/References.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/Residues.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/Stages.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/CostTable.lean
timeout 85 lake env lean -j1 MaskingTest/Explore/PINIJoined/Paths.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIJoined/StrongGates.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIJoined/GateCandidates.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIJoined/RegisterLimits.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIJoined/RegisteredPaths.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIJoined/GeneralWidths.lean
```

## Deviations from the rules

None.
