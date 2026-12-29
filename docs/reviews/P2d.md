# Review of the balanced conversions and the pairwise prefix refresh

## Verdict

**Accept with corrections.** At `ebd2544` the four conversions have the stated correctness, SNI, PINI, sampling and cost results. Both review modules built. The kernel checked the output order, separation of refresh ports and eight least share counts for strict savings. I found no false main Lean theorem or incorrect cost table.

## Goal

Review the fourth pass in `docs/directions/P2.md`, its twenty modules and five tests. Check the changes to the third-pass comments against the earlier review. Library file names below are relative to `Masking/Explore/PINIConv/`. Report line numbers refer to the reviewed revision.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `RecB2ACost.lean` 12 to 14, introduction to `recB2A_extra_root` | `Rec.expand` includes its child. By `run_expand` each call adds the cost of that child to the refresh. At four shares and width 32 the children cost (152,16) each. The two complete calls cost (328,44). Mask generation and recombination together cost (24,12). The example in `Costs.lean` checks the numbers in the kernel. | “For `n ≥ 2`, mask generation and recombination together cost at most the two calls to `fullRefresh n k` at the root. For `n ≥ 4` the counts agree exactly.” Keep the theorem. |
| Misleading | Report 358 to 375 and 377 to 382. `RecExpand.lean` `run_expand`, `RecMerge.lean` `Adder.Sound` and `Strong`, `RefreshLoop.lean` `run_prop` and `run_loop` | The report mentions a parent budget but gives only the child threshold here. At one share and positive width the identity leaf and its full refresh return the input. One output request with zero probes determines it. The loop row at 462 gives the right strict bound. | Insert “For each parent transfer let P consist of probes in its region and O of requested output indices. Assume `P.card + O.card < n`. The adder may ask for at most this total on each operand separately. Each expansion charges at most its own internal probe count. Apply the same strict bound to the masked sum and recombination at their respective interfaces.” Qualify each strong propagate bound by the same budget. Keep the unrestricted child case split in `Trace.sim`. |
| Misleading | `RecProgram.lean` 40, `call`. `RecCall.lean` 54 to 71, `Trace` and `run_call`. `RecB2A.lean` 114, `recB2A_buildOk`. Report 357 and 462 | In `Ports.lean`, `randomOutput` is well formed and has every random port. It has no share port. With one available input, identifier 1 fails to resolve but `call` on `[1]` succeeds and returns `[0]`. An appended program already has typed gate inputs. `ReadsRands` asserts port coverage. | “`call` checks resolution of the selected sources, presence of every output, share list length and tape capacity. `run_call` assumes a well-formed callee with a port for every random coordinate, known input wires of the stated length and enough tape. Each new gate or random probe has a matching callee wire. `buildOk` checks the flag, final counter, output dimensions and resolution.” In the refresh row replace “reads all random coordinates” with “has a port for every random coordinate”. |
| Misleading | Report 341, 344 and 454 to 462. `RecB2AProgram.lean` 58, `Adder.b2aBody`. `RefreshProgram.lean` 80, `xorRefreshAdder` | Each internal A2B node emits its own zero. `ksAddM` emits an all-ones word and uses the supplied zero only in nonfinal rounds. The pairwise adder ignores the supplied zero. The `Refresh` predicate permits constants inside its parameter. At zero shares there is no first output. | “Each internal node supplies its zero to both padding lists and the adder interface. At a B2A nonleaf the outer zero serves the inverses, the head of the mask list and the final adder interface. For `n > 0` the first output is the input XOR plus the sum of the masks. The embedded pairwise adder ignores the parent zero and adds no constant outside its refresh parameter. The `fullRefresh` instance adds none.” |
| Weak | `RecExpand.lean` 104 and `RecMerge.lean` `Child.complete` | The generic expansion uses completeness to obtain `ReadsRands`. Its call simulation uses only that consequence. Completeness holds for every recursive child actually used. | “The expansion theorem assumes a complete child. The call proof only needs its random ports.” A more general helper can take `(hrc : ReadsRands c)` at this use of `run_call`. |
| Weak | `RecRecombine.lean` 30, `tail_requests`. `RecBounds.lean` 66, `Bounds.le` | The cardinality argument repeats the image and erase argument of `B2ASecurity.lean` `tail_card`. The local `hr` repeats `PINIJoined.ksRounds_le_clog_succ`. | Share the tail lemma with the membership conclusion of `tail_requests`. Put `ksRounds_le_clog_succ (k : ℕ) : ksRounds k ≤ Nat.clog 2 k + 1` with the common round bounds. |
| Weak | Report 612 and 622 to 627, balanced recursion | The source list names the main comparisons but does not place the quadratic result next to the earlier share and probe counts. | Add “Research note 02, rows 8 and 16 and section 6, records quadratic conversion costs. The earlier CGV14 probing argument uses at least `2t + 1` shares according to the search evidence. The adapted prime conversion in SPOG19 has SNI with `t + 1` shares. Here both directions use `t + 1` word shares modulo `2 ^ k`.” |
| Cosmetic | `RecA2B.lean` 134, `recA2B_isProbingSecure`. `RecChain.lean` 34, `Chain.large` | The comment describes the encoding premise. The conclusion concerns observations of the circuit. Only the two local large-count proofs use `Chain.large`. | “The conversion protects additive sharings with one more share than probes.” Use `private theorem Chain.large` if the comparison helper stays local. |

### Checked and found correct

* **Construction and values.** `a2bBody` splits with `take (n / 2)` and `drop (n / 2)`. The lengths add to `n`, including odd splits. Each child returns Boolean shares. The appended entries refer to one fixed zero at the node. The execution order is left child, full refresh, right child, full refresh, addition. `Step.rand` advances over every block. The kernel lemma `refresh_ports` orders every pair of refresh source identifiers across the intervening child trace. The independent uniform tape supplies independence. The counts alone would not establish it.
* **Output wires.** `Adder.a2b_spec` and `Adder.b2a_spec` connect the builder results to `toGadget (wordInterp k)`. Both `_implements` statements range over every input and tape. The review theorem `ordered_output` proves more for every sound adder. With `d + 1` shares the first `d` tape words are the masks in order. The actual list is the input XOR plus their sum, followed by their individual negatives. This covers the two B2A variants and `d = 0`.
* **Probes.** `Trace.step` tracks gates, random words and aggregate XOR-nonlinear operations. `Trace.out` gives each output value. `Trace.probe` covers the new region in the direction needed by the simulator. Its image can only reduce the count. For a child of size `m`, below `p + o = m` SNI costs at most `p` inputs. At or above it the simulator can take all `m ≤ p + o`. The independent refresh requests at most one original child output per internal refresh probe. `unpad` removes the zero positions. `run_merge` adds the two charges under the parent budget. `strong_top` uses `CGV.secure_top` for raw shares and the initial constant. The new regions include fresh ports and all later gates. The extra observation `none` is fixed.
* **B2A simulation.** `MaskSum.sim` charges at most `p + o` Boolean inputs and `p` mask wires. For `d + 1` shares, `MaskSum.recombine` collects probes of mask generation, requests to the masks and requested tail positions in `J`. A recombination probe or a request for output zero leaves `J.card < d`. In the latter case the tail has strictly fewer requests than the output set. `couple_masks` translates a free mask when the total must match. `Couple.seq` composes the conditional permutations on disjoint blocks. Direct probes of masks and of their negatives are included.
* **Orders and sampling.** All four circuits have SNI at `n - 1`, hence NI there and unary PINI at every order. A large order still includes observations with small actual budgets. At a total budget of at least `n`, all indices fit. Probing at order `n` uses `n + 1` shares. The primary `_isUniform_output` results require positive share count. `Rec.Sampling` gives the joint probing and fixed-input `HasUniformOutput` conclusions for all four circuits, including zero shares. The sole empty input has secret zero and one target tuple. Empty fibres of other secrets give vacuous distribution comparisons. Both leaf sizes cost zero. At one share the circuits are identities with order-zero SNI. At width zero there is one possible value per wire. At width one addition agrees with XOR. The builders still count their gates and ports.
* **Refresh choice.** `RefreshKS.Refresh` requires valid outputs, random ports, XOR identity for every tape and SNI at `n - 1`. `run_prop` and `run_loop` charge at most `p` propagate and `p + o` generate indices under the strict budget. `run_add` charges at most `p + o` per input. The standalone `xorRefreshAdd` has NI and the stated probing theorem. The report keeps its PINI open. The enclosing `xorRec` conversions have their own SNI and PINI proofs. Each addition saves `D(i) = 1 + (R - 1) * (2*i^2 - i)` gates at size `i`, with unchanged tape length. The A2B saves the tree sum. The B2A also saves `D(n)` on nonleaves. The bounds are `16*R*n^2` and `24*R*n^2`.

### Cost and boundary evidence

Write `R = max (Nat.clog 2 (k - 1)) 1`, `p = n*(n - 1)/2`, `A = 6*n^2 + n + 1 + (R - 1)*(9*n^2 - 3*n)` and `w = (ksB2ALayers n + 1)*(n - 1)`. The node adds `2*n*(n - 1) + A + 1` gates and `(3*R + 1)*p` words. B2A at `n ≥ 2` adds `A + 1 + 2*w` gates and `(3*R - 1)*p + w` words to A2B. At `n ≥ 4`, `w = 2*p`. This proves the extra root identity with the two children counted once.

For `n = 2^h`, `treeSum_pow` gives an additive equality before natural subtraction. With `u = 2*n*(n - 1)` and `v = h*n`, moving the linear term gives `(8 + 9*(R - 1))*u + 2*(n - 1) - (1 + 3*(R - 1))*v`. The word equality has twice the count on the left after moving the term, so `(3*R + 1)*(u - v)/2` is exact. At `h = 0` both are zero. The B2A closed form needs `h ≥ 1`.

For positive `m`, `treeSum_le` proves `treeSum f m + C*(m + 1) ≤ 2*C*m^2` from `f i ≤ C*i^2` for `i ≥ 2`. The linear term covers the one-unit slack in the split of an odd square. The uniform multipliers for gates and words are (18,4) and (27,6) against `R*n^2`. Replacing `R` with `Nat.clog 2 k + 1` weakens the upper bounds. The lower estimate is `R*n^2 ≤ 2*cost` for `n ≥ 2`. The natural `IsThetaAtTop` statements fix width for quadratic growth and fix `n ≥ 2` for growth like `Nat.log 2 k`. All five little-o theorems compare real casts of both costs as `n` grows at fixed width.

| Comparison | Strict gate saving | Strict word saving |
| --- | --- | --- |
| A2B against the prefix chain | `n ≠ 2` | `n ≥ 3` |
| B2A against the prefix chain | `n ≤ 1` or `n ≥ 4` | `n ≥ 4` |
| A2B against the carry chain at `n ≤ 1` | Every width | No width |
| Same at `n = 2` | 3, 5 and at least 8 | 3, 9 and at least 12 |
| Same at `n ≥ 3` | `k ≥ 2` or `n ≥ 5` | `k ≥ 2` or `n ≥ 6` |

For BCZ and Coron the cost is `I + (R - 1)*S` on the balanced side. Strict saving requires `I < C`. At zero slope that suffices. Otherwise `R - 1 ≤ (C - I - 1)/S`, so the last allowed width is exactly `2^((C - I - 1)/S + 1) + 1`. This includes widths 0 through 3 whenever the initial comparison holds. The old gate limits include the outer `+ 1`. The balanced initial cost already includes its constants. The four `WidthFits` uses agree with the report.

| Width | First gate saving against BCZ | Against Coron | First word saving against BCZ | Against Coron |
| --- | --- | --- | --- | --- |
| 32 | 11 | 11 | 11 | 10 |
| 64 | 12 | 11 | 11 | 10 |

`MaskingTest.Review.P2d.first_savings` in `Costs.lean` proves the eight least elements among **all** `n ≥ 2` by the circuit cost identities and finite arithmetic through 12. For example at 11 shares the balanced gate counts are 14596 and 17560 against 14956 for BCZ. At 12 and width 64 they are 20964 against 29970. Minimality does not assert monotonicity past the witness.

### Test evidence and proof hygiene

* In `MaskingTest/Explore/PINIConv/`, the decision examples in `RecA2B` and `RecComparison` are kernel corollaries via `fastIsNI_iff`, `fastIsSNI_iff` and `fastIsPINI_iff`. The report labels them correctly. The guards independently run decisions at widths 1 and 2 on zero through two shares and on the listed refresh instances. `RecB2A` reuses one support per circuit. The correctness checks on four tape formulas can repeat tapes. The wider `RecComparison` grid checks the cost functions. Its first savings are printed by `#eval` over 2 through 23. `RefreshAdd` uses the stated 70 and 63 parameter pairs. `RecTable` prints actual circuit fields.
* Review guards compare all ten strict inequalities on the real circuits for `0 ≤ n ≤ 6`, `0 ≤ k ≤ 13`. They test the finite upper endpoints and their successors using cost functions for `0 ≤ n ≤ 17`, with widths 0 and 64 for empty or constant cases. Formula evaluation reproduced every pair for the nine circuits at both widths and all six reported share counts. The output order checks use five tape and input formulas at one through six shares and widths 0, 1, 2, 4, 9, 17 and 32. Constant counts agree at zero through six shares and widths 1, 3, 4 and 32. These are compiled checks.
* The third-pass edits state the joint uniformity hypothesis, positive bit count, aggregate operation count, translation condition, budget and fixed-width growth. They agree with the reviewed declarations. I found no naming conflict. In sample profiles of `RecChain`, `RecBounds`, `RecRecombine` and `RefreshAdd` I saw no near-limit `decide`. The bounded width decision in `RecChain.two_words` and the small branch arithmetic are finite. The profile is a timing sample on a shared machine.

## Improvements

1. State the strict transfer budgets and the exact port checks at the interface. Include the two refresh intervals and the ordered output lemma in the circuit contract.
2. Name the two refresh costs separately from the costs of the children. Keep the eight least-element statements with the width comparisons so a changed threshold fails a check.
3. Share the tail-count and round-bound lemmas. Compare the embedded pairwise adder directly with `PINIJoined.compactCore_cost` and `compactCore_separateIndices`. Their gate and word formulas agree for the embedded call. A proof of an index-preserving transfer for this adder would be a separate result.

## Not examined

I did not repeat the coordinator's full build, audit or declaration comparison. I did not enumerate large probe supports, construct the exponential circuits at large share counts, or inspect external papers. I did not compare complete gate lists with published software.

## Not done and open points

Minimal cost, minimal refresh count, PINI of the standalone two-input adder, depth and glitch security are **not proved** by this review. No reported numerical check disagreed with the independent evidence. The original library and reports are unchanged.

## Sources

**V** applies to local text read in full. **M** denotes memory. **D** denotes review derivations and tests. No memory-only literature claim is needed. Paper evidence below comes from `docs/research/02-conversion-algorithms.md`. Its search and abstract qualifications still apply.

* **V**. `README.md`, `Masking.lean`, `docs/research/README.md`, research note 02, `docs/proofs/REPORT.md`, `docs/reviews/P2c.md`, the fourth pass and following sections of `docs/directions/P2.md`, the twenty `Rec*` and `Refresh*` modules of the pass, and the five named tests.
* **D**. The probe and cost accounting above, the two review modules and the comparison with the local compact core.

| Earlier work recorded in note 02 | Relation to the reviewed results |
| --- | --- |
| Coron, Großschädl and Vadnala, CHES 2014, row 8 and section 6 | Both directions already have quadratic share cost. The note gives `O(n² k)` operations and randomness, and `O(n² log k)` operations with a prefix adder. The random arithmetic masks, A2B, addition and XOR recombination have this precedent. The early `n ≥ 2t + 1` probing condition has search evidence. Here the concrete circuits prove SNI with `t + 1` shares and all-order PINI. The local linear fold called `cgvA2B` has cubic share growth. |
| Coron, Großschädl, Tibouchi and Vadnala, FSE 2015, row 9. Barthe et al., Eurocrypt 2018, row 14 | The former is a first-order logarithmic prefix comparison with three words according to search evidence. The latter has higher-order NI prefix addition and SNI conversion with a cubic simple A2B. These precede the addition technique. |
| Schneider, Paglialonga, Oder and Güneysu, PKC 2019, rows 16 and 17 | The adapted prime conversions have `O(n² log k)` cost and order-`t` SNI at `n = t + 1`. The separate bitwise B2A for arbitrary moduli costs `O(k n²)` and uses random residues. This pass counts full words modulo `2^k`. |
| Coron 2017 and Bettale, Coron and Zeitoun 2018, rows 12 and 13 | SNI B2A with exponential share cost and width-independent operation counts. The note lists `14*2^n - 12*n - 21` and `10*2^n - 6*n - 13` operations with search evidence. The strict thresholds here use actual local gates and ports. |
| Bronchain and Cassiers, TCHES 2022, row 21. Bache and Güneysu 2022 and Liu et al. 2024, hardware rows 3 and 4 | The note records bitsliced PINI conversions and addition for word and prime moduli with search and abstract evidence. It also records hardware PINI adders and A2B with glitches. The local cost model counts word gates and ports. The search did not confirm the bitsliced cost tables. |

The local evidence gives precedents for the conversion methods, growth rates and security notions. I found no matching earlier statement there for this trace contract, exact split and savings, ordered wire law, empty-share sampling theorem or cost thresholds. The local isolated propagate proof and compact prefix core are direct comparisons for the refresh variant.

## How to check

Run the two modules separately. Both built by name.

```sh
timeout 110 lake build MaskingTest.Review.P2d.Costs
timeout 110 lake build MaskingTest.Review.P2d.Ports
```

## Deviations from the rules

None.
