# Review of the third pass on Boolean to arithmetic conversion

## Verdict

**Accept with corrections.** The correctness, SNI, PINI, output uniformity and cost theorems hold for the stated parameters. The review proves the order of the actual output shares and the four first savings at width 32 among share counts of at least two. The report and comments need more precise hypotheses, probe budgets and evidence for the operation counts.

## Goal

Review the third pass at `3f839c2` as merged in `67979f4`. Check the circuit, the proof on its wires, the comparisons, the four imported review results and the tests. Check the revised descriptions of earlier results. The library directory is `Masking/Explore/PINIConv/`. The review tests are in `MaskingTest/Review/P2c/`. The report is `docs/directions/P2.md`.

## Results

### Findings

I found no wrong main Lean statement. Each proposed replacement below applies to the indicated text. The Lean statements can stay as written.

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | Report line 73, `seqCircuit_isSNI_one_of_uniformRefresh` | `Compose.lean` lines 146 to 151 takes separate premises `h₁` and `hu`. The identity wiring `a2bWires 1` has 1-NI and no random words. On input `(0,0)` it always returns that pair. Both `(0,0)` and `(1,1)` share XOR zero. See `a2bWires_output` and the two examples in `Outputs.lean`. | “Assume independent tapes, `c₁.WellFormed`, `ReadsRands c₂` and a surjective encoding. Assume 1-NI of the first stage and, for each fixed input, the joint law of independent uniform intermediate sharings. First-order probing security of the second stage gives 1-SNI of the composition.” |
| Misleading | `B2AProgram.lean` lines 40 to 54, `recombineM`, `ksB2AM` | The fold reads position zero. Subtraction computes `z - rᵢ`. In the compiled `withOne` example, `k = 2`, `z = 1` and `r₀ = 0` give tail share 1. `B2A.run` requires zero and valid inputs. | “Recombine a nonempty list of valid shares using the specified refresh layers.” For `ksB2AM` use “Given a valid zero wire `z`, `d + 1` known Boolean shares and enough fresh ports, add `d` fresh words. Return the recombined sum and the negatives of those words.” |
| Misleading | `B2ASecurity.lean` lines 13 to 16 and 72 to 80, `B2A.sim_run`. Report lines 272 to 281 | With `d + 1` shares the local premise is `P.card + O.card ≤ d`. Requesting every output would fix every mask. `space` uses the budget and either a recombination probe or a request for index zero. | “Let `P` contain probes in the program region and `O` contain output indices. Assume `P.card + O.card ≤ d`. A recombination probe or a request for output zero then leaves a free mask. At most `P.card` input shares suffice.” |
| Misleading | Report lines 239 and 247, `KS.add_masks` and `B2A.couple_masks`. `B2ACoupling.lean` lines 127 to 138 | `KSConversion.lean` lines 119 to 133 limits the regional requests. The coupling matches the total under `want`. Its hypothesis is `want → J.card < d`. At `d = 0` no mask exists. | “For regional probes with `P.card + O.card ≤ d`, the fold requests at most `P.card + O.card` accumulator shares and `P.card` mask wires.” For the coupling use “Compose block permutations. When the total is required, assume `J.card < d` and translate a free mask to match it.” |
| Misleading | `B2ARecombine.lean` lines 12 to 16 and 218 to 223, `sim_recombine`. Report lines 265 to 270 | With three shares there are zero layers and two XORs. A probe in the XOR chain can occur with no layer available. The proof uses `bare_sim` for this case. | “Take at most `d` regional probes on `d + 1` shares. For `d ≤ 2` use the direct XOR fold. For `d ≥ 3` there are `d` layers. A probe in the XOR chain leaves a layer without probes.” |
| Misleading | Report line 243, `ksB2A_xorNonlinearCount`. `B2ACost.lean` lines 30 to 32 | The theorem counts all symbols outside `WordOp.IsXorAffine` together. The predicate in `Masking/Circuit/Basis.lean` also excludes `neg`, `or` and `add`. The theorem gives no separate equalities for `sub` and `and`. One ISW product has `n²` AND gates. | “Proved total outside the XOR-affine basis, `d + d * ksAddAnds n R`. Inspection of the builder gives `d` subtractions and `d * (3 * R - 1) * n²` AND gates.” Mark the split as D, with compiled checks in the review. |
| Misleading | `B2AProgram.lean` line 28, `ksB2ARand`. `B2AExecution.lean` lines 28 to 31, `Masks.raw` | At `(2,2)` the addition fold uses 3 words. The reverse conversion uses 4. `BCZ.masks` reads from `base + s.nextRand`. The initial state has counter zero, while `run_masks` admits later states. | “The `d` initial masks and the addition fold together use `ksCgvRand n k` words. Each layer adds `d` words.” For `raw` use “The fresh inputs form the block starting at `base + s.nextRand`.” |
| Misleading | `B2ACost.lean` lines 13 to 15, `ksB2A_size_add` | At four shares `recombineM` uses 18 refresh gates and 3 XORs. The first resharing in `ksCgvA2B` costs 6 gates. | “The `d` subtractions and the `d` final XORs match the `2 * d` gates of the first resharing. Each refresh adds `2 * d` gates.” |
| Misleading | Report line 110, `secB2A_size` | The PINI column gives the width condition. The cost cell omits it. `Masking/Gadgets/ModQ/B2A.lean` line 581 assumes `1 ≤ k`. At `n = 1, k = 0` the left side is at least 2 and the right side is zero. | “For `k ≥ 1`, size plus `2 * n` equals `k * (ModQ.bitGates n + 2 * n)`. At every width the declared count is `k * n * (n - 1)` random residues.” |
| Misleading | `MaskingTest/Explore/PINIConv/Recombine.lean` lines 11 to 12, `firstXor` example | The proof takes `0 < k`. At width zero the word type is a singleton. The report includes the condition. | “At positive width the total and any one input share do not determine the first XOR of four shares.” |
| Weak | `B2ASecurity.lean` line 204, `ksB2A_isUniform_output` | The positive count is sufficient. At zero shares the tape and the fibre over the input XOR are singletons. The review proves the same conclusion for all `n,k`. | Keep the existing interface. Add “For a fixed input, uniformity also holds at zero shares by the singleton case.” See `ksB2A_uniform` in `Outputs.lean`. |
| Weak | `B2AComparison.lean` line 95 and report line 253, `ksB2A_cost_isLittleO` | The width is a parameter outside both limits. For each fixed `n ≥ 2` the two costs grow without bound in `k`. | “At every fixed width, both counts are polynomially bounded in `n` and are little o of `2^n` as `n` tends to infinity.” |
| Weak | Report sources, `ksB2A` | Rows 16 and 17 of the local conversion note give polynomial comparisons with different dependence on width and share count. | Add “Compare SPOG19, rows 16 and 17. Its prime-modulus variant costs `O(n² log k)`. Its bit conversion for general moduli costs `O(k n²)` for a word of `k` bits.” |
| Weak | `B2ACoupling.lean` lines 69 to 76, `Couple.seq` | The split of the mask vector repeats private `CGV.Transfer.split_two` in `Masking/Gadgets/CGV14/Transfer.lean` lines 180 to 191. The dependent choice of the second permutation serves a distinct purpose. | Expose the existing split lemma with its current statement. Use `obtain ⟨e, split⟩ := CGV.Transfer.split_two (k := k) (base := base) (s := s) (u := u) (r₁ := r) (r₂ := l) (by omega) hu`. Keep the relation and permutation argument. |
| Cosmetic | `B2ACost.lean` lines 81 to 84, `ksB2A_randCount_le` | `KSCost.lean` uses the same ceiling logarithm argument. `PINIJoined/PrefixBounds.lean` has `ksRounds_le_clog_succ`. | Put the common bound in the prefix cost dependency and reuse it at the three sites. Keep dependencies from the additions to the conversions in their present direction. |

### Checked and found correct

* `ksB2ABody` supplies zero before the case split. `ksB2ALayers` is zero for at most three shares and `n - 1` otherwise. The existing `refreshLastM` in `Masking/Gadgets/Linear.lean` uses a separate fresh word for each of the first `d` shares. It XORs the same words into the last share. Each layer preserves XOR and uses `2 * d` gates and `d` words.
* `ksB2A_buildOk`, `ksB2A_wellFormed` and `ksB2A_complete` validate the program, output positions and input layout. `ksB2A_implements` is `Implements` on `(ksB2A n k).toGadget (wordInterp k)` with XOR input, additive output and the identity on secrets. Its quantifiers cover every input sharing and tape.
* `ksB2A_isSNI` bounds input requests by the number of internal probes at order `n - 1`. `CGV.secure_top` accounts for raw inputs and the initial constant. The remaining region contains the fresh ports and all later gates. The transfer also matches the selected output wires. The extra probe `none` always returns the default value. `ksB2A_isNI` and unary `ksB2A_isPINI` follow. The latter takes any `t`. `ksB2A_isProbingSecure` uses `n + 1` shares for `n` probes.
* `Contracts.lean` gives the same four statements as `MaskingTest/Review/P2/Contracts.lean`, up to namespace and binder names. `secB2A_isPINI` uses `[NeZero q]` and `1 ≤ k` for the bit inputs. `shortMaskB2A_not_isPINI` concerns the gadget at order one and width `d + 2`. `seqMap_surjective_iff` assumes a well-formed first circuit and characterizes coverage of the second tape. `evenB2A_except_input` requires equal left shifts and an index below 25 distinct from 2. The raw port stays visible.

### Output law and boundary cases

The review theorem `MaskingTest.Review.P2c.ksB2A_output` uses `Word.output_list`, `B2A.run_masks`, `KS.add_masks` and `B2A.run_recombine`. For `n = d + 1`, let `r i` be tape entry `i` for `i < d`. Lean checks the ordered list of the actual output wires for all widths, inputs and tapes.

```lean
(xorSum (x 0) + ∑ i, r i) :: List.ofFn (fun i => -r i)
```

For fixed input and total tape length `w`, each target sharing determines the first `d` entries by negating its tail. Its head follows from the sum. Thus it has exactly `(2^k)^(w-d)` preimages (D). The library theorem `ksB2A_isUniform_output` proves uniformity on the whole subtype of sharings with the specified sum for `0 < n`. Its proof uses SNI, cancellation and surjectivity.

For the simulation, let `b₁,b₂,b₃` count probes in mask generation, addition and recombination. `sim_recombine` requests at most `b₃` accumulator indices. It needs equal totals only for a nonempty observation. At three shares the proper partial XOR equals the total XOR the last share. At four or more shares, a layer without probes can change its masks to match all later shares for equal totals. The addition fold needs at most `b₂ + b₃` input shares and `b₂` mask wires. Each requested tail share fixes one more mask at most. `Couple.seq` permits the permutation of the second block to depend on the first block. Its conclusion retains the two relations on the same complete executions.

| Parameters | Meaning |
| --- | --- |
| `n = 0` | Empty input and output lists decode to zero. At positive width other secrets have no such sharing. The circuit has one constant gate and no random words. SNI has order zero. |
| `n = 1` | Identity wiring after one constant. The tape is empty and the correct arithmetic sharing is unique. SNI and probing security have order zero. |
| `k = 0` | Every word and every tape of the declared length has one possible value. The syntactic counts still include the generated gates and ports. |
| `k = 1` | Addition and XOR coincide. The general circuit still performs the fold. `R = 1` through width 3. |
| `t ≥ n` | The PINI extension uses all indices once the probe budget plus requested indices reaches the share count. Smaller requests retain the original guarantee. This gives no additional order of probing security. |

### Costs and comparisons

Write `d = n - 1` in natural numbers, `p = n*d/2`, `L = ksB2ALayers n` and `R = max (Nat.clog 2 (k - 1)) 1`. The exact counts reduce to

* `1 + d * (6*n² + 3*n + 1 + 2*L + (R-1)*(9*n²-3*n))` gates,
* `d * (n + L + (3*R-1)*p)` random words.

The gate excess over `ksCgvA2B` is `2*L*d`. With `H = n³ * (Nat.clog 2 k + 1)` the uniform upper bounds are `13*H + 1` and `5*H`. The two cubic theorems use natural-valued `IsThetaAtTop` at each fixed width, including zero. The two width limits use `Nat.log 2 k` at each fixed `n ≥ 2`. The little-o result casts the costs to real functions of `n`. `ksB2A_eventually_lt k` gives one eventual conjunction for all four comparisons at that width.

`B2A.widthFits_iff` is exact. For initial cost `a`, step `b` and limit `c`, `a ≥ c` excludes every width, including when `b = 0`. If `a < c` and `b = 0`, all widths qualify. Otherwise, for `a < c` and `b > 0`, the last qualifying width is `2^((c-a-1)/b+1)+1` with natural division. The example `(a,b,c) = (2,4,6)` ends at 3. The next width reaches equality.

The report explicitly restricts its width-32 search to share counts 2 through 24. The kernel theorem `first_savings_32` proves the least elements over **all** `n ≥ 2` from the existing cost equalities. The proof uses finite checks below each witness. It constructs no exponential circuit at a large share count.

| Strict saving at width 32 | Least share count | Prefix and reference counts at that share count |
| --- | ---: | ---: |
| Gates against BCZ | 14 | 105730 and 120072 |
| Gates against Coron | 13 | 84073 and 84520 |
| Words against BCZ | 14 | 16913 and 24560 |
| Words against Coron | 12 | 10417 and 12248 |

The qualifier `n ≥ 2` matters for the coordinator's BCZ gate observation. At one share the prefix conversion uses one gate, BCZ uses two and Coron uses one. At zero shares all three cost one gate and zero words. At two shares and width 32 the costs in gates and words are `(152,16)`, `(12,2)` and `(10,2)` respectively. The report makes no universal claim about small share counts. Gate and word savings can begin at different counts. At `(8,1)` the prefix cost is `(2962,497)` and Coron costs `(2560,740)` by the cost functions (D).

### Evidence from tests

| File | Evaluation | Kernel proof |
| --- | --- | --- |
| `MaskingTest/Explore/PINIConv/B2A.lean` | One shared support computation for NI, SNI and PINI and exhaustive correctness at `(0,2)`, `(1,2)`, `(2,0)` through `(2,3)`. All inputs on four tape formulas at `(3,1)`, `(3,2)`, `(3,4)`, `(4,2)`. The formulas can coincide at width one. Builder and costs at 48 pairs. | For three shares and every width, correctness and the three Boolean equalities follow from the general theorems and the verified equivalences. The report labels them correctly. |
| `MaskingTest/Explore/PINIConv/Recombine.lean` | The guard uses cost functions at 108 pairs. | The isolated first XOR of the bare four-share fold fails the stated local simulation requirement at positive width. |
| `MaskingTest/Explore/PINIConv/B2AComparison.lean` | The guards use adjacent widths for finite nonempty boundaries and widths 0 and 32 for the constant or empty cases. Actual sizes at 36 pairs. The printed search restricts only the BCZ gate test explicitly to `n ≥ 2`. The other three tests tie at zero and one. | The library has the four unrestricted width equivalences. |
| `MaskingTest/Review/P2c/Outputs.lean` | Eight seeds at each of 48 pairs with 1 to 6 shares and widths 0, 1, 2, 3, 4, 9, 10 and 32. A separate guard checks the nonzero subtraction input. | Ordered output formula for positive share counts, fixed-input uniformity at all share counts, identity wiring examples. |
| `MaskingTest/Review/P2c/Costs.lean` | Direct `countOps` counts for subtraction and AND, aggregate count and costs at 84 pairs. | Width boundaries, one-share gate counts and the four least share counts. |

### Proof hygiene

The public `B2A.Masks`, execution lemmas, `Couple.imp` and `Couple.seq` have uses across files. `B2A.sim_run` has a local caller and provides a reusable transfer statement. I found no clear public helper to hide or declaration that breaks the naming conventions. The final raw-input accounting in `ksB2A_isSNI` parallels `ksCgvA2B_isSNI`. Both use `CGV.secure_top`. A common lemma could take the local transfer and the singleton input layout. Profiling `B2ASecurity`, `B2ARecombine` and `Contracts` gave cumulative tactic times of about 337, 188 and 54 ms in one run per file. I saw no indication of a near-limit `decide`. The original finite support checks run as compiled guards.

## Improvements

1. Expose the ordered output equation next to `ksB2A_implements`. It gives the exact tape positions for downstream composition. The proof is in `Outputs.lean`.
2. State separate symbol counts for `WordOp.sub` and `WordOp.and` on the generated program. Track both through the fold and refresh layers. The current aggregate theorem and the 84 evaluations give checks for this refinement.
3. Include the four least share counts with the range `2 ≤ n` and the comparison with polynomial B2A algorithms. The proof in `Costs.lean` uses only the existing cost identities and small finite decisions.

## Not examined

I did not read external papers, compare published wire lists, time every declaration, enumerate large tapes, or repeat the coordinator's build, audit and declaration comparison. I checked changed comments on earlier modules against the relevant statements. I did not review every earlier proof again.

## Not done and open points

Minimality of the refresh schedule, optimality of the costs and a separate general theorem for each gate symbol are **not proved** here. The isolated XOR example concerns the local contract. Security of a different complete recombination design is **not proved** here. I did not construct a new conversion or change a library declaration.

## Sources

**V** means the indicated local text was read in this session. **D** means a derivation or check of this review. **M** means memory. I used no memory-only literature claims. The literature entries below refer to the local notes. Their paper evidence retains the qualifications in those notes.

* **V.** `README.md`, `Masking.lean`, `docs/research/README.md`, the important helpers in `docs/proofs/REPORT.md`, `docs/directions/P2.md`, `docs/reviews/P2.md`, `docs/reviews/P2b.md` and the earlier review contracts. The third-pass source units are `B2AProgram`, `B2AExecution`, `B2ACost`, `B2ARecombine`, `B2ACoupling`, `B2ASecurity`, `B2AComparison`, `Contracts`, `KS.add_masks` and the three test files above.
* **V.** `docs/research/02-conversion-algorithms.md`, software rows 8, 9, 12 to 17, 20, 21 and 23, hardware rows 3, 4 and 6, and its cost discussion. `docs/research/03-security-notions-and-composition.md`, sections 1.7, 2, 3.2, 6 and 7. `docs/research/04-lower-bounds-and-complexity.md`, section 2.1.
* **D.** The review theorems and guards, the preimage count, and the comparisons with the local cost recurrences. The search of this project found no earlier statement of this exact builder, its tape coupling, the four width equivalences or the least share counts for these circuits. The four contracts already occur in the first review.

| Prior result in the local notes (V) | Relation to this result (D) |
| --- | --- |
| Coron, Großschädl and Vadnala, CHES 2014, row 8. Random arithmetic shares, A2B, secure addition and XOR, reported `O(n² k)`. The note uses later sources and search evidence for the original probing conditions. | The design idea predates this circuit. Here the accumulator starts at the Boolean input, uses `n - 1` prefix additions and has a gate-level SNI proof at order `n - 1`. |
| Coron, Großschädl, Tibouchi and Vadnala, FSE 2015, row 9, first-order logarithmic prefix addition and A2B (search evidence). Barthe et al., Eurocrypt 2018, row 14, NI prefix adders modulo `p` with `2^w > 2p` and a cubic simple SNI A2B. | Prefix rounds and the NI addition ingredient have precedents. The reviewed result gives B2A over words of width `k` with exact gate and tape counts. |
| Schneider, Paglialonga, Oder and Güneysu, PKC 2019, rows 16 and 17. A prime-modulus SNI variant costs `O(n² log k)`. `SecB2A_q` includes powers of two and costs `O(k n²)` operations and residues. Coron, Gérard, Montoya and Zeitoun, 2022, row 20, report `O(n²)` for a single bit via tables (search evidence). | Polynomial cost in the share count is known. This word circuit costs cubic in the share count for fixed width and logarithmic in width for a fixed count of at least two. The single-bit unit differs. |
| Coron, CHES 2017, and Bettale, Coron and Zeitoun, TCHES 2018, rows 12 and 13. The width-independent SNI operation counts are `14*2^n - 12*n - 21` for `n ≥ 2` and `10*2^n - 6*n - 13` for `n ≥ 1` from search evidence. Row 23 describes the extension of BCZ to general moduli by Coron, Gérard, Trannoy and Zeitoun, 2023, with Lepoint in 2024 (abstract and search evidence). | The local `coronOps_closed` and `bczOps_closed` solve the operation recurrences. Local tape lengths are `3*2^n - 3*n - 4` and `3*2^(n-1) - n - 2` in those ranges. The note leaves the published Coron tape count unconfirmed. The reviewed thresholds use `size` and `randCount` of the library circuits. |
| Bronchain and Cassiers, TCHES 2022, row 21, bitsliced PINI addition and conversions (search and abstract evidence). Bache and Güneysu, 2022, hardware prefix addition. Liu et al., 2024, hardware PINI A2B. Shahmirzadi and Hutter, 2024, hardware PINI B2A at orders one and two (the latter two from abstract evidence). | PINI conversions have precedents. This proof uses standard probes on word circuits. Hardware latency, registers and glitch security have different specifications. |
| Cassiers and Standaert, 2020 and 2021, PINI and order extension. Goudarzi, Prest, Rivain and Vergnaud, 2021, unary SNI implies PINI. The refresh note lists full pairwise SNI with `n*(n-1)/2` words and simple additive NI with `n-1` words. | The PINI corollary uses the unary implication. The proof for `refreshLastM` uses the total and the placement of probes across layers. It assumes no standalone SNI theorem for a simple layer. |

## How to check

The two review modules built by name. The profiler commands inspect individual source files.

```sh
lake build MaskingTest.Review.P2c.Outputs
lake build MaskingTest.Review.P2c.Costs
lake env lean -Dprofiler=true -Dprofiler.threshold=50 Masking/Explore/PINIConv/B2ASecurity.lean
lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIConv/B2ARecombine.lean
lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIConv/Contracts.lean
```

## Deviations from the rules

None.
