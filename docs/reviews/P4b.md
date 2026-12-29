# Review of the second pass on PINI addition and conversion bounds

## Verdict

**Accept with corrections.** The separate-index proofs, two PINI adders, exact costs and conditional gate bounds hold as stated. The review verifies the pair-mask positions, the input coverage requirement and the comparisons against one realized conversion circuit. The report and comments need to distinguish the free B2A cost from the two named choices, the core from the complete adder, and the conditions for the simulation and savings.

## Goal

Review `825394c` as merged in `67979f4`. Check the two prefix programs and their transfer proofs, the comparison boundaries, the shorter operand refreshes and the hypotheses of the gate results. The library directory is `Masking/Explore/PINIJoined/`. The review tests are in `MaskingTest/Review/P4b/`. The report is `docs/directions/P4.md`.

## Results

### Findings

I found no wrong main Lean statement. The proposed text keeps the statements and the definitions unchanged.

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | Report line 121, `ksPiniAdd_vs_conversion`. `PrefixComparison.lean` lines 117 to 122. Also `compactAdd_vs_conversion` | The expression uses `2*r` for two copies with the same word count. At `n = 1, k = 2, r = 1` each direct adder uses zero words and the path uses two. The report gives the general condition correctly at lines 180 to 184. | “For two copies of a B2A with costs `b,r`, either direct adder always saves gates. It saves words exactly when `2 ≤ n ∨ 0 < r`. For Coron and BCZ this reduces to `2 ≤ n`.” In the comment use “Positive `r` suffices even at one share.” |
| Misleading | Report line 206, `MaskingTest/Explore/PINIJoined/Compact.lean` lines 31 to 45, `check` | The builder check uses `compactBody`. The cost comparisons and executions use `c := compactAdd n k`. At `(2,1)` the core costs 26 gates and 2 words. The complete adder costs 2 gates and zero words. At width zero all eight seeds give the same input and tape. | “For each of 72 pairs the guard checks `buildOk` on the core. It checks the size, equality of word counts with `ksPiniAdd`, strict gate comparison and eight seeded executions of `compactAdd`. Seeds can give repeated values.” |
| Misleading | `PrefixProof.lean` lines 31 to 32, `prefixAfter_complete` | The theorem assumes `c.Complete`. `Ports.lean` gives a well-formed unary circuit with a declared random word and no port for it. The composition still lacks that port. The review proves both converses. | “Assume the well-formed first stage covers every input share and declared random word. The composition then covers every input share and declared random word.” |
| Misleading | `PrefixSimulation.lean` lines 12 to 15 and 26 to 28, `ksLoop_transfer` | The theorem requires `P` in the loop region and two strict budgets. E.g. `n = 3`, one probe and one request of each kind meet both bounds, although their combined count is 3. The report's simulation section is precise. | “For regional probes `P`, assume `P.card + U.card < n` and `P.card + V.card < n` separately. The propagate and generate input requests fit the respective budgets.” |
| Misleading | `CompactLoop.lean` lines 75 to 90, `compactLoop_transfer` | The value clause assumes the incoming totals are `ksP a b i` and `ksG a b i`. The simulation takes regional probes with `P.card + O.card < n`. | “Starting from the propagate and generate totals at `i`, the loop gives `ksG a b (i + m + 1)`. For regional probes with `P.card + O.card < n`, at most `P.card` propagate and `P.card + O.card` generate shares suffice.” |
| Misleading | `Compact.lean` line 25, `pairOffset` | `pairOffset 2 0 2 = 1` equals the length of the pair list. Both endpoints must lie below `n`. The builder satisfies these bounds. | “For distinct `i,j < n`, return the position of their unordered pair in the ISW list. Otherwise return the list length.” |
| Misleading | `PrefixBounds.lean` lines 13 to 15, `ksPiniAdd_cost`. `CompactProof.lean` line 230, `compactAdd_savings` | The formulas with the refresh and the two constants apply for `n,k ≥ 2`. At `(2,1)` each adder has two gates and zero random words. | “For `n,k ≥ 2` the operand refresh and prefix products use `3*R` random words per pair.” For the savings use “For `n,k ≥ 2` the compact adder saves two constants and `2*n² - n` gates per full round.” |
| Misleading | `ShortRefresh.lean` lines 13 to 16 and 56 to 58, `compactAdd_save_words` | The theorem requires `2 ≤ k`. At `(3,1)` the reference consumes zero words. Its conclusion is existential. | “For `k ≥ 2` there is a PINI adder saving one, two or five words at three, four or five shares respectively. It saves two gates per saved word.” |
| Misleading | `CompactProof.lean` line 134, `compactCore_cost` | In `Compact.lean`, `compactLoopM base 0` calls `ksGenM`. One of the two products outside the full rounds is inside this base case. | “The core uses one initial product, two products per full round and one product in the final generate update.” |
| Weak | `RowRefresh.lean` lines 12 to 15, `rowRefresh_transfer` | The choice of a spare row uses `(A ∪ O).card < n`. The theorem comment states the share limit. The introduction leaves the budget implicit. | “For probes in this region with `P.card + O.card < n`, a row outside the reserved rows and the requested outputs exists.” |
| Weak | Report line 125 and sources, `compactAdd_save_words` | At four shares the existing `fourRefresh` gives a different gate and word cost. See `compact_four_minimum` below. The source list omits the precedents for the refresh schedules and PINI adders. | Add “At four shares and width at least two, `fourRefresh` saves three words at a cost of six extra gates. This is a minimum word count for a fixed compact core preceded by a complete, well-formed 3-SNI XOR identity refresh.” Cite the local refresh and conversion notes below. |
| Weak | `CompactLoop.lean` lines 25 to 41, `gen_value` | Private `KS.run_gen` in `Masking/Explore/PINIConv/KSExecution.lean` lines 52 to 68 already gives the same value identity from validity. `Known` implies validity. | Expose `KS.run_gen` with its current statement. Obtain its execution with `hp.valid` and `hg.valid`. Identify the result with `et` by `Prod.mk.inj` and return its value clause. |
| Cosmetic | `PrefixBounds.lean` lines 55 to 57 and `CompactComparison.lean` lines 29 to 31, local `step` | Both proofs use the same three lines for an initial term and the remaining rounds. | Use one lemma `mul_ksRounds (a k : ℕ) : a * ksRounds k = a + (ksRounds k - 1) * a` in `PrefixBounds.lean`. |

### Checked and found correct

* `SeparateIndices G t` takes `P.card + A.card ≤ t`. The two sets of input indices are `A ∪ X` and `A ∪ Y`. Each of `X,Y` has cardinality at most `P.card`. They can differ. `ksAdd_separateIndices` holds at order `n - 1` for every round parameter, including zero, where the last generate update still runs. `ksSecAdd_separateIndices` specializes to `ksRounds k`. Correctness of addition uses the actual round bound.
* The final generate step charges propagate requests only to internal probes. The final XOR also reads the original propagate indices in `A`. The first ISW product absorbs its output requests. The proof of `ksAdd_separateIndices` uses `CGV.secure_top` for raw inputs and the initial zero. The compact proof starts from the empty program and uses `separateIndices_of_transfer`. Both lift the regional claims to actual circuit observations.
* `prefixAfter c h` and `compactAfter c h` always apply the unary circuit to operand zero and pass operand one through. Their costs add without a small-parameter branch. Only `ksPiniAdd` and `compactAdd` select `piniAdd` for `k ≤ 1 ∨ n ≤ 1`. That branch uses share-wise XOR for `k ≤ 1` and share-wise addition otherwise. It has `n` gates and no random words.
* For well-formed `c`, `prefixAfter_implements` takes preservation of the XOR secret. `prefixAfter_isPINI` takes SNI at order `n - 1`. `compactAfter_spec` takes well-formedness, completeness, the XOR identity and SNI together. `fullRefresh` supplies all four. `onFirst_comp_isPINI` combines `Y` with the extra requests of the first stage. `onFirst_seq_isPINI` uses coverage of the second tape. This gives a common extra set within budget.
* Both complete adders implement `fun s _ => s 0 + s 1` on XOR secrets for every input and tape and satisfy PINI for each `t`. With `n + 1` shares they have probing security at order `n`. At zero shares the decoded inputs and output are zero. With one share the probing order is zero. At zero width every word is unique. PINI above order `n - 1` follows by allowing every input index for requests of total size at least `n`. The probing order still uses privacy of the input encoding.

### Pair masks and the compact loop

Let `p = n*(n-1)/2`. The kernel proofs `pairOffset_lt_iff` and `pairOffset_fibre` in the review use membership and absence of duplicates in `iswPairs n`. Each `q < p` corresponds to exactly two ordered arguments, `(a,b)` and `(b,a)` for one `a < b < n`. The offset for a missing pair is `p` by `List.idxOf`.

`rowRefreshM` advances the counter by `p` and uses the old `base + s.nextRand` as the start of the allocated block. Each `refreshRowM` visits every other column once. Thus each mask enters two rows and every mask read lies in the block (D from the offset theorems and the builder). At zero or one share the block is empty. The review guard checks every gate's random arguments and both block offsets for two consecutive calls at width four and `n = 0` through 9.

`Row.rows` gives the row values and the dependence of every intermediate XOR. The matrix is symmetric with zero diagonal, so `ISW.xorSum_symmetric` gives zero total mask. Each probed gate reserves its row. A fresh port reserves the first endpoint of its pair. The reserved set `A` has at most `P.card` elements. A row outside `A ∪ O` exists under the strict budget. `ISW.shiftEquiv` changes incident masks according to the input differences. These differences vanish on `A`. This preserves probed values and matches every output in `O`. The `Step` conclusion of `rowRefresh_transfer` records `n*(n-1)` gates, `p` words and zero operations outside the XOR-affine basis.

`compactPropM` shifts the propagate shares, refreshes that copy and multiplies it by the original sharing. The full rounds of `compactLoopM` double the shift from `2^i`. The base case updates only generate. `compactLoop_transfer` accounts for `m*(3*p)+p` words, the two products of each full round and the last product. `compactBody` starts with XOR and ISW, then combines the original propagate with the shifted final generate. `compactCore_implements`, `compactCore_buildOk` and `compactCore_separateIndices` hold at all widths and share counts.

### Costs and strict boundaries

Write `R = max (Nat.clog 2 (k - 1)) 1`. The first row holds for all parameters. The other three rows use `n,k ≥ 2`.

| Circuit | Gates | Words |
| --- | --- | --- |
| `compactCore` | `6*n² + n + (R-1)*(7*n²-2*n)` | `(3*R-1)*p` |
| `ksPiniAdd` | `7*n² + 2 + (R-1)*(9*n²-3*n)` | `3*R*p` |
| `compactAdd` | `7*n² + (R-1)*(7*n²-2*n)` | `3*R*p` |
| `carryAdd` | `n² + 3*n²*(k-1)` | `k*p` |

The compact adder strictly saves gates over `ksPiniAdd` exactly at `n,k ≥ 2`. Their word counts agree everywhere. On this range, dividing the gate counts by `n²*R` gives bounds 7 to 9 and 6 to 7 respectively for the ordinary and compact prefix adders. Both word counts lie between one half and twice `n²*R`. The uniform upper bounds use `Nat.clog 2 k + 1` for every parameter pair. The four `IsThetaAtTop` statements fix `n ≥ 2` and use `Nat.log 2 k`.

For `n ≥ 2`, `ksPiniAdd` saves gates over `carryAdd` exactly at width 9, at width 11 for two shares, and from width 12. The compact gate threshold is 8. The word threshold for both is 13. No strict saving occurs at `n ≤ 1`. The review evaluated the actual circuits on 161 pairs, including all widths from 0 through 18 for each share count from 0 through 6 and widths 32, 33, 34 and 64. Each triple below gives gates in the order `ksPiniAdd`, `compactAdd`, `carryAdd`. The word column gives the common prefix count and the carry count per pair.

| Width | Two shares | Three shares | Words per pair |
| ---: | --- | --- | --- |
| 7 | 90, 76, 76 | 209, 177, 171 | 9, 7 |
| 8 | 90, 76, 88 | 209, 177, 198 | 9, 8 |
| 9 | 90, 76, 100 | 209, 177, 225 | 9, 9 |
| 10 | 120, 100, 112 | 281, 234, 252 | 12, 10 |
| 11 | 120, 100, 124 | 281, 234, 279 | 12, 11 |
| 12 | 120, 100, 136 | 281, 234, 306 | 12, 12 |
| 13 | 120, 100, 148 | 281, 234, 333 | 12, 13 |

### Conversion paths and gate minima

`ksPiniAdd_lt_ksCgvA2B` already gives both strict inequalities against the last A2B alone for `n ≥ 2`, including widths zero and one. Both `_vs_conversion` theorems are numerical and quantify over all natural `b,r`. The paths cost `2*b + n + A.size` gates and `2*r + A.randCount` words for `A = ksCgvA2B n k`. The Coron and BCZ specializations at zero shares are cost statements. The BCZ correctness theorem assumes a positive count.

The review theorem `prefix_path` uses `exists_convAdder_circuit` with any well-formed, complete, correct B2A satisfying PINI at order `n - 1`. It supplies a single well-formed addition circuit with exactly those costs and PINI at all orders. Both direct comparisons hold for that same witness. An example applies the theorem to `ksB2A` for all `n,k`. This checks that the circuit hypotheses can hold. The result makes no assertion of completeness of the realized path.

`gate_intervals_four` needs `2 ≤ k` and two lower bounds on all well-formed, correct, two-share 1-PINI circuits, one for each direction. No input completeness premise occurs. The conclusion in `ℕ∞` has lower bounds 4, upper bound `min (5*k+5) (28*ksRounds k-1)` for A2B and 7 for B2A. `gate_minima_two` additionally needs two width-two witnesses with exactly four gates and one word. It proves both minima equal 4 and the least word count under the four-gate limit equal 1.

I compared the types in the report's proposed applications with the separate source declarations `PINILimits.four_le_size_of_isPINI_a2b`, `four_le_size_of_isPINI_b2a`, `exists_isPINI_a2b_two` and `exists_isPINI_b2a_two`. The directions, circuit type, order, hypotheses and cost equalities match. These declarations supply the required types in the separate source. The closed applications are **not proved** in the reviewed revision. The report accurately describes their status.

### Operand refresh choices

`compactAdd_save_words` gives one complete, well-formed, correct witness that satisfies PINI at every order and achieves both savings. Its proof selects `refreshThree` or `ringRefresh`. The conclusion quantifies existentially over the adder. It does not specify a unique circuit or minimize either cost. All changes below are relative to `compactAdd` for `k ≥ 2`.

| Shares | Operand refresh | Refresh gates and words | Change in total gates | Words saved | Evidence |
| ---: | --- | --- | ---: | ---: | --- |
| 3 | `refreshThree` | 4, 2 | −2 | 1 | Library theorem |
| 4 | `ringRefresh 4` | 8, 4 | −4 | 2 | Library theorem |
| 5 | `ringRefresh 5` | 10, 5 | −10 | 5 | Library theorem |
| 4 | `fourRefresh` | 18, 3 | +6 | 3 | Review theorem |

`compact_four_minimum` instantiates `compactAfter_spec` with `fourRefresh` and uses `MaskedCircuit.le_randCount_of_xorRefresh`. With the compact core fixed, three words are least for a well-formed, complete 3-SNI XOR identity refresh at four shares and `k ≥ 2`. The kernel checks the minimum total for this family, correctness, completeness, PINI at every order and the six extra gates. At width 32, `compactAdd 4 32` costs `(528,90)` and this witness costs `(534,87)`.

### Evidence from tests

| File | Evaluation | Kernel evidence |
| --- | --- | --- |
| `MaskingTest/Explore/PINIJoined/Prefix.lean` | Order-one PINI of the two-share adder at widths 2 and 3. At width 4 the three component checks cover `fullRefresh`, `iswMul` and `xorGadget`. All three widths use every input on one tape. Width 4 adds two examples. | The library proves correctness and PINI for all parameters. |
| `PrefixCosts.lean` in the same test directory | Costs, bounds, carry and two path comparisons at 162 pairs. The three tabulated path checks add component costs. | `fastIsPINI (ksPiniAdd 2 4) 1 = true` follows from `fastIsPINI_iff` and `ksPiniAdd_isPINI`. The report marks this separately. A full input and tape enumeration would have `2^40` pairs. |
| `Compact.lean` in the same test directory | Standalone row refresh builder, size, correctness and SNI at `(2,3)`, `(3,1)`, `(3,2)`. PINI at `(2,2,1)` for `compactAdd`. The 72 other cases have the scope stated in the findings. | The library gives a regional transfer theorem and the complete adder results. |
| `CompactCosts.lean` in the same test directory | Both strict carry comparisons and the gate bound at 162 pairs. Both savings for the three selected refreshes at widths 2, 3, 4, 8, 32, 64. The table values at `(2,32)`, `(3,32)` and `(4,64)` match the guards. | Exact costs, inequalities and existential savings in the library. |
| `MaskingTest/Review/P4b/Rows.lean` and `Ports.lean` | Direct read positions and multiplicities for two successive refreshes. | Two offset characterizations, a missing-port example and `complete_after_iff` for both compositions. |
| `MaskingTest/Review/P4b/Costs.lean` and `Refresh.lean` | Core costs, both carry comparisons and the strict word condition at 161 pairs. Actual four-share costs at widths 2, 3, 4 and 32. | Small-parameter examples, `prefix_path`, its `ksB2A` instance and `compact_four_minimum`. |

### Proof hygiene

`ksRounds_small` has a finite `decide` on `Fin 13` and callers in both comparison files. The specialized row lemmas are private. The loop transfers are useful public interfaces. `ksAdd_separateIndices` retains a genuine parameter beyond its sole local specialization. I found no clear unused public helper or inconsistent public name. Profiling `PrefixComparison`, `RowRefresh` and `CompactLoop` gave cumulative tactic times of about 244, 216 and 261 ms in one run per file. One `simp` event in `CompactLoop` took 101 ms. I saw no indication of a near-limit decision.

## Improvements

1. Include the four-share minimum for the fixed core and the two different gate and tape costs. The review proof in `Refresh.lean` reuses the existing lower bound and refresh.
2. Give the two direct comparisons with the same realized conversion circuit. The review proof in `Costs.lean` covers all widths and every eligible B2A. It separates numerical bounds from existence and security.
3. Expose the exact input coverage and mask-position conditions proved in `Ports.lean` and `Rows.lean`. These statements let another builder reuse the refresh at a nonzero random offset.

## Not examined

I did not read external papers, compare hardware implementations, profile every declaration, repeat the coordinator's mechanical checks or run the full width-four enumeration. I compared the external gate statements as source text only. I did not import or build the separate declarations.

## Not done and open points

PINI of either core alone, necessity of the two refresh placements and a global minimum over all PINI adders are **not proved** here. The four-share minimum fixes the core and the type and security contract of the first stage. The exact gate specializations require the lower bounds and witnesses described above.

## Sources

**V** applies to the indicated local text read in this session. **D** denotes the review's own checks and derivations. **M** means memory. I used no memory-only literature claims. The entries below give the evidence available in the local notes. They make no claim of direct access to those papers.

* **V.** `README.md`, `Masking.lean`, `docs/research/README.md`, the important helpers in `docs/proofs/REPORT.md`, `docs/directions/P4.md`, `docs/reviews/P4.md`, the five `Prefix` modules, `Compact`, `RowRefresh`, `CompactLoop`, `CompactProof`, `CompactComparison`, `ShortRefresh`, the additions to `GateBounds` and the four tests listed above.
* **V.** The definitions of `SeparateIndices`, `onFirst` and `seqCircuit`, the transfer and composition statements used above, the four gate declarations in `Masking/Explore/PINILimits/Four.lean` and `Gates.lean` in separate source, and the refresh descriptions and statements in `Masking/LowerBounds/Refresh/ThreeShares.lean`, `Randomness.lean`, `Masking/Explore/Refresh4/Ring.lean` and `Four.lean`.
* **V.** `docs/research/02-conversion-algorithms.md` rows 8, 9, 12 to 14, 16, 17, 21 and hardware rows 3, 4, 6. `docs/research/03-security-notions-and-composition.md` sections 1.7, 2, 3.2 and 4. `docs/research/04-lower-bounds-and-complexity.md` section 2.1.
* **D.** The review checks, minimum for the fixed compact core, proof of the port equivalences and specialization to a single conversion path. The search of this project found no earlier statement of the exact separate-index transfers for these builders, the cost thresholds for these three adders, or the gate and word intervals for these specific circuit classes.

| Prior result in the notes (V) | Difference in this pass (D) |
| --- | --- |
| Cassiers and Standaert, 2020, PINI and the refresh of one input before an SNI product. The 2021 paper gives the order extension according to the note. | The reviewed argument uses a two-input adder with separate extra index sets. It invokes a unary SNI stage on operand zero. The generic composition lemma is from the earlier pass. |
| Coron, Großschädl, Tibouchi and Vadnala, FSE 2015, logarithmic first-order secure addition and A2B (search evidence). Barthe et al., Eurocrypt 2018, higher-order NI prefix addition modulo `p` and SNI A2B. | Logarithmic prefix addition predates this work. The two complete word adders here satisfy PINI with explicit gate and tape counts. The bound uses prefix rounds. It does not measure circuit depth. |
| Bronchain and Cassiers, TCHES 2022, bitsliced PINI addition and conversions (search and abstract evidence). Bache and Güneysu, 2022, pipelined HPC2 Kogge-Stone, Sklansky and Brent-Kung adders. Liu et al., 2024, hardware PINI A2B. Shahmirzadi and Hutter, 2024, hardware PINI B2A at orders one and two (the last two from abstracts). | Both PINI addition and conversion have precedents. The two adders here use ordinary word probes. Hardware results also specify registers, glitch assumptions or latency. |
| The ISW pairwise refresh uses `n*(n-1)/2` independent words. The simple additive NI refresh uses `n-1`. The HPC construction at three shares uses two masks. Cassiers and coauthors give four and five masks at four and five shares in `opt-refresh`. | The pair schedule and shorter operand refreshes have precedents. The new regional proof accounts for the sequence of gate reads and fresh mask ports. The ring circuits combine the masks before the share. The alternative with three words at four shares uses the existing word circuit `fourRefresh`. |
| Barthe et al., JCEN 2020, parallel SNI refresh with `ceil(t/3)*(t+1)` words. Battistello, Coron, Prouff and Zeitoun, CHES 2016, `n*(log₂ n - 1/2)` for powers of two (abstract evidence). Mathieu-Mahias, 2021, SNI with `O(n log n)` over finite Abelian groups. Goudarzi, Prest, Rivain and Vergnaud, 2021, IOS refresh. | A smaller count alone does not supply the SNI premise of `compactAfter_spec`. The theorem also needs a circuit over the word signature with identity, valid outputs and complete inputs. |
| CGV14 and SPOG19 give polynomial B2A costs, including `O(k n²)` for general moduli in SPOG19. Coron 2017 and Bettale, Coron and Zeitoun 2018 give SNI B2A with width-independent exponential operation counts (search evidence). | The direct comparison fixes prefix A2B and permits arbitrary nonnegative B2A costs. Only its named specializations use Coron and BCZ. The comparison uses local word gates and declared random words. |

## How to check

The four review modules built by name. The profiler commands inspect individual source files.

```sh
lake build MaskingTest.Review.P4b.Rows
lake build MaskingTest.Review.P4b.Costs
lake build MaskingTest.Review.P4b.Refresh
lake build MaskingTest.Review.P4b.Ports
lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIJoined/PrefixComparison.lean
lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIJoined/RowRefresh.lean
lake env lean -Dprofiler=true -Dprofiler.threshold=100 Masking/Explore/PINIJoined/CompactLoop.lean
```

## Deviations from the rules

None.
