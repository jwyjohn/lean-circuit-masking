# Review of the fifth pass on PINI conversion circuits

## Verdict

**Accept with corrections.** The four circuits meet the stated correctness and security contracts. All 96 cost pairs and 50 depth pairs agree with the actual circuits. The mask simulation counts requested tail outputs correctly. Its introductory comment omits them. Several descriptions need narrower hypotheses. Both direct A2B trees pass the two-share order-one SNI evaluation at widths zero through three. General SNI for these two trees remains open.

## Goal

Review commit `3707e17` at the merged revision `ad5f6e4`. Check the fifth pass of `docs/directions/P2.md` against the Lean statements and the circuits. Library paths below are relative to `Masking/Explore/PINIConv/`. Original tests are in `MaskingTest/Explore/PINIConv/`. Review tests are in `MaskingTest/Review/P2e/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `DirectMasks.lean` 12 to 15, module comment and `finish` | At two shares and width one take no probes and request output 1. This costs one. That output equals the negative of the sole additive mask. Matching it fixes the mask. The review guard `tailMatches` checks all four inputs and sixteen tapes. The proof includes `pick ns T` in `J`. | “Internal probes and requested tail outputs can fix masks. A fold probe or a request for output zero leaves a free mask to match the total.” Keep the argument in `P2.md` 699 to 708. |
| Misleading | `P2.md` 575, `Direct.Core.spec` and `Direct.run_merge` | The whole-tree conclusion has three fields. The execution equality and `Step` at one split occur in `run_merge`. The induction retains the specification of each child. | “Separate index bounds give PINI at each split. The whole tree has builder acceptance, the exact gate count and the child contract.” |
| Misleading | `DirectTransfer.lean` 66, `Child`, and `Price.lean` 18 to 19, module comment | The structural conditions alone permit `a2bWires 2`. This complete, well-formed PINI circuit has zero gates. On (1,1) the sum is 2 and the XOR is 0. See the kernel example in `MaskingTest/Review/P3b/Certificates.lean` 38 to 46. | “A correct PINI child needs valid output selections and a port for each random coordinate.” In `Price` use “The last two minima range over all well-formed correct two-share 1-SNI word conversions at width two.” |
| Misleading | `DirectBounds.lean` 49, `Direct.tape` | `Rec.Bounds.lower` assumes at least two shares. At n = k = 1 the quadratic expression is one and the tape length is zero. | “For all n the tape uses at most `3 * ksRounds k * n^2` words. For `2 ≤ n` it uses at least half of `ksRounds k * n^2`.” |
| Misleading | `DirectProgram.lean` 36, `Direct.dense` | `prefixM` makes one final generate update after `ksRounds k - 1` full updates. The round counts at widths three and four are one and two. | “The compact core runs `ksRounds k` rounds, with at least one at every width.” |
| Misleading | `P2.md` 964 to 969, size of the enumeration | The six exponents apply to the fourth-pass circuits. For example, at (3,1) the direct A2B and B2A input and tape counts are `2^15` and `2^17`. See the table below. | “For the fourth-pass `recA2B`, `recB2A` and their XOR variants, full enumeration at three or more shares was omitted.” Name the fifth-pass circuits separately. |
| Misleading | Task synopsis of the fifth pass, `Price.lean` 83, `strongSparseA2B_lt_iff` | With two shares both `strongSparseA2B` and `xorRecA2B` use `3 * ksRounds k + 1` words. The refreshed sparse circuit saves one gate. | “Against `xorRecA2B`, `strongSparseA2B` saves gates exactly for `2 ≤ n` and random words exactly for `3 ≤ n`.” The report at 666 to 671 already gives both thresholds. |
| Weak | `P2.md` 580, `SparseXor.lean` 56, `run_propagate` | The regional set P covers the new suffix gates. The alias positions are in `pick ps O`. A direct probe of an earlier wire belongs to its original region. | “The transfer handles requested prefix aliases at their original input indices. Only suffix XORs introduce new probes in this step.” |
| Weak | `P2.md` 939 to 942, tests `Price.lean` 17 and `DirectTable.lean` 18 to 19 | The test prints both small SNI decisions. The library proves both by kernel reduction. Both test files rebuild the final refresh using `thenRefresh`. | “The test prints the decisions. The two minimum proofs check them in the kernel.” Use `strongSparseA2B n k` for the final column and both test comparisons. |
| Cosmetic | `DirectTransfer.lean` 78, `truncate`, and `DirectMasks.lean` 54, `tail_requests` | These repeat the private proofs `unpad` in `RecExpand.lean` 83 and `tail_requests` in `RecRecombine.lean` 30. | Give the two earlier lemmas doc comments and public names `Rec.unpad` and `Rec.tail_requests`. Use them in both proofs and keep the existing public `Direct.tail_requests` as a specialization. |

### Checked and found correct

* Each circuit has one input and one output sharing with n shares. The equations use `wordInterp k`, addition modulo `2^k` and XOR. The identity holds on every input and tape. The interface proofs cover valid output selections and ports for every input and declared random coordinate.
* The dense and sparse A2B proofs use `IsPINI` for every order. The B2A and the sparse A2B with an output refresh also have `IsSNI` at order `n - 1`. Probing security uses n probes with `n + 1` shares and the appropriate private input encoding.
* All four strict comparisons for each of the dense A2B and the new B2A hold exactly for `2 ≤ n`. The sparse A2B saves gates against the dense circuit at that same threshold and has equal tape length. Both comparisons for the refreshed circuit hold with the separate thresholds above.
* The three family minima, the two global width-two SNI minima and both A2B limits have the stated domains. The fifth pass labels its general depth formulas and the two-share substitution as D.

### Circuit contracts and boundary cases

With `a = n / 2` and `b = n - a`, `Core.merge` calls the left child on the first a positions. It pads on the right and refreshes the n positions before calling the right child. The right result occupies the last b positions. One zero gate supplies both padding lists. The calls have separate tape blocks. The left refresh is the first operand refresh of the adder. There is no second expansion refresh.

`Rec.Trace.pini` uses `IsPINI.each_order` to propagate requests even at the child share count. For a parent observation with fewer than n probes and requests combined, `Core.Sound` gives two extra sets. Each set has at most one index per local probe. The left refresh absorbs the left requests. The right restriction and shift preserve the original requested positions. Thus `Isolated` needs at most one additional input per regional probe. The top proof accounts for raw ports and the initial constant. The sparse version reuses the first a left wires in the initial propagate list. All ISW products remain. The proof of `sparse_sound` checks the modified program.

For B2A put `d = n - 1` and assume `n ≥ 2`. The program draws d additive masks. It converts these d words, appends zero, refreshes and adds the Boolean input. The head is the input XOR plus the mask sum. The ordered tail contains the negatives. For length at most three, `fold` uses a direct XOR. Each longer call first refreshes the last row and reserves its last share. The pair count is `J = n*d/2 - 3` with natural subtraction. At four shares it is three.

`GivenTotal` assumes agreement on the XOR and selected inputs. `match_front` fixes the refresh tape when the accumulator is observed. Otherwise a translation matches all front words. An observed mask gets zero translation. `run_fold` has no local probe limit. In `finish` the parent budget applies to internal probes and requests together. The free-coordinate argument only applies when the total must match. It covers both a nonempty fold observation and a request for the head. `thenRefresh_isSNI` uses NI of the sparse tree and a single final full refresh for the other strong circuit.

At zero shares there is one empty input. Both decoders give zero. At one share both decoders return the input. All four programs have zero gates and zero words in these cases. SNI at order zero and PINI at order zero have only the empty observation. When the combined PINI request reaches n, the simulator can complete the requested set to all indices. Smaller observations still have their original budgets. At width zero the word type is a singleton. At width one addition is XOR. The nonleaf builders retain a round and their port counts even at these widths. At width two the direct trees are valid and more costly than the dedicated four-gate witnesses.

### Counts, minima and limits

`SplitSums` counts internal nodes only. Let F be `pairCount n`, H be `mass n`, T be `leftCount n`, p be `n*d/2` and R be `ksRounds k`. The increment at the new leaf with index i is the binary digit sum for T. For H it is one plus the binary length at positive i. The identity `F + T = n*d` includes the empty and singleton trees. Summing the merge counts gives `A = 14*R*F + (5*R+2)*H + d` and `W = 3*R*F`. The perfect tree formulas, the bounds with constants 14 and 3 and the growth statements agree. Logarithmic growth assumes a fixed `n ≥ 2`.

The sparse costs are `A-T,W`. The output refresh adds `2*p,p`, giving `A+F,W+p`. Relative to the earlier XOR tree this saves `F,F-p`. The new B2A costs at `n ≥ 2` are `A(d) + G(n) + 2*(d+J)` gates and `W(d) + 3*R*p + d + J` words. Here G is the dense cost of one merge. The gain against each earlier B2A includes the smaller mask conversion. `Direct.balance` justifies the subtraction in `spare`. The additional propagate savings in `piniRecB2A_savings` include the final core only when a split exists.

`Price.Minima` has two separate `IsLeast` fields. They allow different witnesses. The predicates select circuits by equality. Lines 727 to 756 and 951 to 953 give the family restriction. The following minima hold for all n and k.

| Predicate | Members | Candidates sufficient for both separate minima |
| --- | --- | --- |
| `Strong` | `ksCgvA2B`, `recA2B`, `xorRecA2B`, `cgvA2B`, `strongSparseA2B` | Carry chain and refreshed sparse tree |
| `DirectA` | `Strong` plus `piniRecA2B`, `sparseRecA2B` | Carry chain and sparse tree |
| `DirectB` | `ksB2A`, `recB2A`, `xorRecB2A`, `bczB2A`, `coronB2A`, `piniRecB2A` | `prefixB` and `piniRecB2A` |

`prefixB_cell` includes the outer constant. The exponential pair costs ten gates at two shares for the cheaper choice. At three shares that value is 36. The parity term in `bczGates_closed` has coefficient one when n is even. The BCZ word formula uses `1 ≤ n`. Every full family contains a wiring case with zero cost at `n ≤ 1`. At two shares, widths two and three, the five-circuit SNI gate minima are 29 and 30. The special three-share comparisons in lines 790 to 795 correctly include the two stated cycle circuits.

For fixed k, `F/n^2` tends to one, `H/n^2` and `T/n^2` tend to zero and `p/n^2` tends to one half. The sparse gate and word coefficients are `14*R` and `3*R`. The extra coefficients for the final refresh are one and one half respectively. This gives `(14*R+1)/(14*R)` and `(3*R+1/2)/(3*R)`. For fixed `n ≥ 2`, both sparse costs grow and the final refresh is constant in k. Both width limits are one. The proof uses `6 ≤ n ∨ 12 ≤ k` as a sufficient condition for choosing the sparse trees. For B2A the two families coincide. `b2a_positive` justifies dividing each minimum by itself at `n ≥ 2`.

The global SNI minima at width two require one input and one output of two shares each, well-formedness, decoded identity and 1-SNI. They allow every word operation and unrestricted random word counts. The two four-gate witnesses use one word. The proof converts 1-SNI to 1-PINI and applies the earlier four-gate lower bounds. The upper witnesses use `fastIsSNI_iff` and kernel reduction.

The label D at lines 775 to 784 is correct for the stated family plus `TwoA` and `TwoB`. At two shares `F = T = p = 1` and `H = 2`. The dense gate count is `24*R+5`. The sparse and refreshed counts are `24*R+4` and `24*R+6`. The review test `Checks.lean` proves `two_costs` for all widths. Its `two_upper` proves the three-term upper bound for the unrestricted 1-PINI gate minimum at every positive width. Equality for that global minimum is **not proved** by this substitution. At width three it gives 20 and `fifteen` gives 15.

### Evaluation evidence

The review module `Checks.lean` evaluates `fastIsSNI c 1` on each unrefreshed two-share tree. Both return true at k = 0, 1, 2 and 3. These are eight compiled decisions. The positive-width instances have a nontrivial word type. The same module checks the individual strict comparisons on n from zero to five at widths 0, 1, 2, 3, 4, 8 and 32.

For an n-share input and w declared random words the number of assignments is `2^(k*(n+w))`. These exponents use the declared `randCount` on the actual circuits. They precede any choice of probes.

| (n,k) | Fourth A2B, either | Fourth B2A, either | Dense or sparse A2B | Refreshed sparse A2B | New B2A |
| --- | --- | --- | --- | --- | --- |
| (3,1) | 19 | 27 | 15 | 18 | 17 |
| (3,2) | 38 | 54 | 30 | 36 | 34 |
| (4,2) | 72 | 120 | 56 | 68 | 80 |

The review module `Tables.lean` guards every reported pair at widths 32 and 64. It uses the named circuits and reads their actual gate and word counts. At (8,32), the A2B pairs in report order are (4630,704), (3823,704), (3735,660), (3723,660) and (3779,688). The B2A pairs are (7344,1152), (6056,1152) and (5097,947). I found no discrepancy with the coordinator's evaluations.

The original tests have the following scope.

* `Direct` decides correctness and PINI for n and k from zero to two. Its larger checks use nine assignments per circuit and parameter pair. The power-of-two guards use the count functions.
* `DirectB2A` uses the same small grid with SNI as well. At larger parameters it checks the sum and ordered tail on twelve assignments for each of ten share counts from zero through nine and eight widths.
* `DirectTable` checks the refreshed tree's SNI on the small grid, the refresh gate increment, two strict comparisons and two B2A gain equations. It prints the cost table. `Price` checks the three candidate reductions on 64 pairs, the BCZ formula through 24 shares, the digit bounds through 128 shares and the sufficient comparison condition on a separate grid.

### Depth

`tableDepth_eq` holds for every `Rec.Circuit n k` and every natural weight function on `WordOp k`. The maximum includes unused gates. `conversionDepths_eq` identifies both columns with `MaskedCircuit.depth` on `recA2B`, `xorRecA2B`, `piniRecA2B`, `ksCgvA2B` and `cgvA2B` in this order. The nonlinear weight charges AND, OR, addition and subtraction. Only AND occurs among these four operations in these five circuits.

The kernel example in `DirectDepth` gives (14,2), (14,2), (13,2), (14,2) and (6,1) at (2,1). I reran its compiled equality with `DepthModel.predicted`. Both columns agree on the stated 81 pairs. The 50 published depth pairs also pass the independent equality guards in the review. Neither the row recurrences nor the asymptotic depth bounds have a general Lean proof here.

**D.** In `iswMulM` the diagonal AND traverses n minus one XORs. For a lower column j in row i, the cross term with inputs at j and i traverses two XORs before the fold. The other term traverses one. The remaining fold costs `n-1-j`. This gives the vector recurrence in `DepthModel.mul`. With the nonlinear weight, one ISW product adds one to the maximum. Each nonfinal propagate step adds two for the ISW refresh and one for the pairwise refresh. The generate increment over an addition is therefore `max (R+1) (2*R-1)` or `R+1`. Heights are `Nat.clog 2 n` and `n-1` for the tree and the chain. In `secAddM` at widths zero and one the initial product contributes to the maximum and has no path to the next sum. This explains the separate carry case and the distinction between the two depth measures.

### Proof hygiene

The ten older modules changed only their comments. They are `RecA2B`, `RecB2A`, `RecB2ACost`, `RecB2AProgram`, `RecCall`, `RecExpand`, `RecMerge`, `RecProgram`, `RefreshLoop` and `RefreshProgram`. The new names use the existing namespace and suffix conventions. `Direct.foldWords_step` has only one use, inside `DirectFold`. It could be private. `Direct.finish` generalizes the earlier recombination argument to an arbitrary fold satisfying `GivenTotal`.

The single-worker profile of `Price.lean` reported 2.50 seconds of cumulative type checking. The two longest reported checks took 1.08 and 1.04 seconds. I found no indication of a decision near the evaluation limit. These timings depend on load.

### Comparisons with earlier work

These comparisons use the cited local accounts. Evidence labels for papers remain those of the notes.

* Note 02, software rows 8, 16 and 17 and §§6 and 12, describes the recursive conversions of Coron, Großschädl and Vadnala (CGV14). Their B2A uses fresh arithmetic shares, A2B, a secure addition and XOR recombination. The note gives quadratic cost in n and linear cost in k. It reports `n ≥ 2*t+1` for the initial probing argument with limited source evidence. Schneider, Paglialonga, Oder and Güneysu (SPOG19) give a quadratic variant for prime moduli with SNI and `n=t+1`, with cost `O(n^2 log k)`. Their separate general-modulus B2A costs `O(k n^2)`. The present circuits use words modulo `2^k`, preserve child indices and use one converted block of d masks in B2A. I found no earlier statement of this exact split, sparse alias transfer or shrinking fold contract in the notes.
* Note 02, rows 9 and 14, gives first-order Kogge and Stone A2B by Coron, Großschädl, Tibouchi and Vadnala (CGTV15) and higher-order modular prefix addition by Barthe et al. (BBE+18). The latter has NI adders and a cubic simple SNI conversion. The present proof uses separate operand budgets and an embedded compact prefix adder. The fourth-pass balanced circuits already have quadratic dependence on the share count. I found no counterpart to the binary digit cost formulas, exact savings or depth identities for these programs.
* Note 02, rows 12 and 13, reports SNI B2A by Coron (2017) and Bettale, Coron and Zeitoun (2018). Their reported operation counts are `14*2^n - 12*n - 21` for `n ≥ 2` and `10*2^n - 6*n - 13` for `n ≥ 1`, with limited source evidence. Those counts include random draws under the convention in §1. The family comparison separates Lean gates and words and includes the outer constant. The local BCZ word recurrence predates this pass. I found no earlier statement of these family minima, either limit ratio or the global four-gate SNI minima in the notes.
* Note 03 §§1.7, 2 and 3.2 attributes the PINI definition and composition to Cassiers and Standaert (CS20). Propositions 3 to 5 cover composition, linear gadgets and a refresh on one input before SNI multiplication. The extension to all orders at equal share count is recorded through CS21. Here each child can have fewer shares than the parent. The proof tracks how its positions embed. Note 02, row 21, already reports bitsliced PINI conversions and addition by Bronchain and Cassiers (2022) with search and abstract evidence.
* Note 04 §1.3 and note 03 §4 describe PINI1 and PINI2 multiplication and the glitch-robust HPC family. Note 02, hardware rows 3, 4 and 6, reports prefix adders by Bache and Güneysu, A2B by Liu et al. and B2A by Shahmirzadi and Hutter. Those hardware results measure bit randomness or registered latency. The present depths use weighted word gates in the standard probing model.

## Improvements

1. Resolve SNI for the unrefreshed trees. The two-share cases reduce to single-output laws once PINI holds. General orders require joint observations. This determines which circuits belong in the SNI comparison.
2. Prove the vector recurrences for the five builders against `tableDepth`, including the unused generate gates. Derive the nonlinear formulas and the unit depth bounds from those recurrences.
3. Connect the family predicates to explicit correctness and security theorems for every member. Include the specialized two-share bounds as separate results. This would let later comparisons reuse the eligibility proofs and the measured costs together.

## Not examined

I did not open external papers, inspect hardware implementations, rerun the coordinator's mechanical checks or review later passes. I read the original tests and reran `DirectDepth`. I used independent guards for the costs, thresholds, input counts and small SNI decisions.

## Not done and open points

General SNI of the two direct A2B trees, optimality of the partial refresh, global optimality of the general families and the general depth formulas are **not proved** here. I did not enumerate joint probes at three or more shares. The price limits depend on the named candidate sets.

## Sources

* V. The fifth pass of `docs/directions/P2.md`, its six test files, the cited Lean statements and definitions, the comment changes in the ten earlier modules and the two new review tests. V applies to the local texts read in this session.
* D. The boundary examples, comparisons, two-share specializations and depth analysis. The literature discussion uses the local descriptions in research notes 02 §§1 to 3, 6 and 12, 03 §§1.7, 2, 3.2 and 4, and 04 §1.3. No external paper has label V in this review.
* M. No literature statement from memory.

## How to check

Run each command separately.

```sh
timeout 140 lake build MaskingTest.Review.P2e.Checks
timeout 170 lake build MaskingTest.Review.P2e.Tables
timeout 120 lake env lean MaskingTest/Explore/PINIConv/DirectDepth.lean
timeout 90 lake env lean -j1 --profile Masking/Explore/PINIConv/Price.lean
```

## Deviations from the rules

None.
