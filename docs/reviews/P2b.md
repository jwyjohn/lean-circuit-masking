# Independent review of the prefix adder and A2B

## Verdict

**Accept with corrections.** I found no false main Lean statement. The prefix adder has NI at order `n - 1`. The A2B has SNI at that order and PINI at every order. Both gate comparisons hold, including the exception at width ten. The corrections concern documentation and the status of earlier results. Both new review modules build. The cheaper refresh proof covers the isolated update. Its use in the full adder remains open.

## Goal

Review the second pass at `b8663bb` and the changes following [the first review](P2.md). Library file names below refer to `Masking/Explore/PINIConv/`. “Report” means [the direction report](../directions/P2.md). Original test names refer to `MaskingTest/Explore/PINIConv/`. The new evidence is in [Bounds.lean](../../MaskingTest/Review/P2b/Bounds.lean) and [Refresh.lean](../../MaskingTest/Review/P2b/Refresh.lean). [Contracts.lean](../../MaskingTest/Review/P2/Contracts.lean) belongs to the first review.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `KSExecution.lean` 13, `run_gen`. `KSProgram.lean` 76 to 80 and 109 to 112 | The final call to `ksGenM` reads both `pg.1` and `pg.2`. At width three, inputs (1,1) and (3,1) have the same initial generate word 1. Their next generate words are 1 and 3. The kernel checks the distinction in `Bounds.lean`. Report 152 is correct. | “The final round reads both words and updates only the generate word.” |
| Wrong | Original test `Even.lean` 14 to 17, `evenA2B`, `naiveEvenB2A`, `naiveEvenA2B` | This unchanged comment attributes every width-three check to a library proof. It gives no widths for the direct substitutions. Report 206 to 214 already supplies the correction. P2 lacked permission to edit this file. | “At widths 1 through 5 the guards check builder success, size, correctness, 1-PINI and failure of 1-SNI. The library proves size, 1-PINI and failure of 1-SNI at 2 and 3. It also proves builder success and correctness at 2. Both direct substitutions pass correctness at 2 and fail 1-PINI at 2 and 3.” |
| Misleading | `KSProgram.lean` 46 to 47, 147, 152, 166, 173 to 174. `KSSecurity.lean` 12, 196. Report 137, `ksAdd_isNI` | `ksAddM` runs `R - 1` full rounds and an unconditional last round. `ksAdd_zero_eq_one` holds by `rfl`. At zero the program still has two ISW products. `ksAdd_implements` and `ksAddRand_eq` correctly assume `1 ≤ R`. | “Parameter `R` gives `max R 1` rounds. NI holds for every parameter. For `1 ≤ R`, correctness follows from `k ≤ 2 ^ R + 1`.” Use “each nonfinal round” at line 35. |
| Misleading | `KSRound.lean` 12 to 14, 70, 127, `sim_gen`, `sim_prop`. `KSSecurity.lean` 12 to 14, 137, `sim_add`. `KSConversion.lean` 14 to 17, 229, `ksCgvA2B_isSNI`. Report 136 | The local transfers require probes in the call's region and `P.card + O.card < n`. With no internal probes, all `n` outputs of a resharing recover its input at positive width and positive share count. Report 155 gives the bound. | “For internal probes `P` in the region and output requests `O` with `P.card + O.card < n`, the update requests at most `P.card` propagate shares.” For the full adder use “at most `P.card + O.card` shares of each operand”. For the conversion use “At order `n - 1` the simulator requests at most `P.card` arithmetic shares.” |
| Misleading | `KSBounds.lean` 14 to 15, `ksAddM`, `onesShares` | Each addition receives the initial zero wire. An adder gate reads it only when `n ≥ 2` and `ksRounds k ≥ 2`. With one round the program is definitionally independent of `z`, as checked in `Bounds.lean`. | “The conversion supplies one zero wire to the resharings and additions. An addition uses it for the constant sharing when `n ≥ 2` and `k ≥ 4`.” |
| Misleading | `KSExecution.lean` 233, `ksSecAdd_buildOk` | `MaskedCircuit.buildOk` checks the final counter. The caller supplies the base to `freshRand`. In `Bounds.lean`, `overlap` declares one share and one random port. It passes with base zero and returns the share. The actual adder supplies `randId 2 n 0`. | “The gate checks pass, the allocation counter matches the declared count, and the output lists and wire identifiers validate.” |
| Misleading | `Compose.lean` 11, 21 to 35, 73 to 85, 94 to 144. `Seq.lean` 482 to 517. `Table.lean` 156 to 179. Report 58 to 59, composition and refresh corollaries | The main text explains restrictions that the individual summaries omit. The two-intermediate-sharing example in `Contracts.lean` disproves unrestricted SNI composition. The uniform rule has different premises. | “Use independent tapes. For the NI and SNI composition rules use one intermediate sharing and a common order. For PINI from NI and SNI use order `n - 1` for both, one input, one intermediate sharing, at most one output and `n` shares throughout.” Add to the circuit rules “Assume `c₁.WellFormed` and `ReadsRands c₂`.” For `refreshThen` require `ReadsRands c`. For `thenRefresh` require `c.WellFormed`. Keep the finite tuple in the uniform rule and the general PINI composition rule. |
| Misleading | `LogA2B.lean` 105, `ksA2B_readsRands`. `Table.lean` 110, `fullRefresh_readsRands` | `ReadsRands` at `Seq.lean` 262 quantifies over `src`. The kernel example `unusedPort` has this property with zero gates. | “Each declared random word has a program input.” |
| Misleading | `EvenA2B.lean` 11 and `EvenB2A.lean` 12, module titles | The input at index 2 exposes the entire word. At width two, 0 and 2 shift to the same word. The gate dependence and the tape are distinct. The B2A body and report 29 to 34 explain this correctly. | Use “Two-share A2B with mask `r <<< 1`” and “Two-share 1-PINI B2A with mask `r <<< 1`”. Add “Input wire 2 exposes `r`” to the A2B text. |
| Misleading | Report 94, 100, 203 and `Table.lean` 33 to 34, `secB2AWord` and `shortMaskB2A` | The historical account of the direction is accurate. The table of current results omits `Contracts.lean` 122 and 131. | “The review proves `secB2A_isPINI` for the bit-input circuit for every `n,t` when `1 ≤ k` and `q ≠ 0`. Its size plus `2 * n` is `k * (ModQ.bitGates n + 2 * n)`. It uses `k * (n * (n - 1))` random residues. The review proves failure of 1-PINI for every `shortMaskB2A d`.” Keep the one-word wrapper separate. |
| Weak | `KSCost.lean` 67, `ksSecAdd_size_le` | The theorem gives the upper bound for `1 ≤ n`. The exact size supports the stronger growth claim. `ksSecAdd_size_bounds` in this review supplies both bounds. | “For `1 ≤ n` the gate count is at most `9 * n ^ 2 * (Nat.clog 2 k + 1)`.” |
| Weak | `KSProgram.lean` 29 to 42, `ksPropM`. Report 150 to 158, 190 to 192 | Multiplication by the constant is a uniform SNI refresh. The guard omits refresh in one isolated update. The comparison with a cheaper SNI refresh is absent. | “The constant product costs `3 * n ^ 2 - 2 * n` gates. A pairwise XOR refresh costs `n * (n - 1)` gates with the same random count. The isolated network accepts either. Transfer for the alternative inside this builder is not proved.” |
| Weak | Report 227 to 232, `ksSecAdd`, `ksCgvA2B`, `evenB2A` | The source list omits the closest high-order NI and SNI comparison in research note 02, row 14, and the PINI comparison in row 21. The source of the shifted wire lists remains implicit for B2A. | “The prefix circuit adapts the local carry recursion to the simple resharing chain. Compare Barthe et al. (2018) for high-order NI addition and SNI conversion, and Bronchain and Cassiers (2022) for bitsliced PINI. We derived the shifted circuits from Goubin's method. We did not compare the complete wire lists with published implementations.” Cite the local note for each comparison. |
| Weak | `KSExecution.lean` 26, `shift_xor`. `KSRound.lean` 31, `join_keep`. `KSConversion.lean` 150 to 201, 230 to 251 | The shift induction and transfer framing have public counterparts. The conversion repeats the final accounting of the simple A2B. | Import `Masking.Gadgets.CGV14.Ripple`. Use `CGV.xorSum_linear (isXorLinear_shiftLeft d) a` and `Transfer.next` with the restriction below. Share the last step after `secure_top` between the conversions. |
| Weak | `Seq.lean` 99 to 166, `Compose.lean` 50 to 71, `TwoShare.lean` 174 to 211 | The first review's reuse findings remain. The changes here concern comments. | Use `Wire.castAdd`, `Program.appendedWire`, `Program.append` and their trace lemmas. Apply `IsNI.comp_isSNI_tight` to `P.toRight ∪ G₂.outWires O`. Reuse `FixedProgram.Values` and `Values.gate` in a common helper. |
| Cosmetic | Report 67, 77. `Table.lean` 24 | `Loc` is a predicate and `Values` is a structure. Row 77 leaves the statement column empty. Several bullets in the module give no cost theorem. | Mark `Loc` and `Values` as definitions. Put “Widths 1 through 5, correct, 1-PINI, failure of 1-SNI, `6 * k + 8` gates” in the statement column for `evenA2B`. Keep “evaluated”. Use “The list gives PINI results and selected cost theorems.” |

### Checked and found correct

* `ksSecAdd_implements` uses two Boolean sharings and computes the sum modulo `2 ^ k`. `ksCgvA2B_implements` uses one arithmetic sharing and returns a Boolean sharing of the same secret. Both quantify over all input tuples and tapes.
* Both `buildOk` and `WellFormed` results apply to the actual builders. `ksCgvA2B_complete` covers every share and random source. The adder also uses the standard layout of `MaskedCircuit.build`.
* The NI, SNI, PINI and probing statements have the orders in report 137 to 141. The conversion uses the adder's program transfer. The proof needs no PINI premise on the adder.
* The closed costs, both conversion growth theorems, both strict size comparisons and every evidence label in report 177 to 183 agree with the declarations and tests.

### Carry windows and small cases

`ksLoopM` implements a parallel prefix recurrence on words. At shift `d = 2 ^ i`, both updates use the old `P`. The generate update combines `G` with `P &&& (G <<< d)` by XOR. The propagate update combines `P` with a new sharing of `P <<< d` by AND. This doubles the carry window at each step. The final XOR uses the original `x ^^^ y`. The builder lists gates sequentially. The number of prefix rounds alone gives no circuit depth theorem.

The kernel proves in `add_eq_xor_ksG_iff` that the word identity holds for all inputs exactly when `k ≤ 2 ^ r + 1`, even for `r = 0`. The sum discards the last carry. For a longer word, all ones plus one gives a discrepancy at bit `2 ^ r + 1`. The missing carry enters the window at position one. `ksRounds_le_iff` proves that `ksRounds k` is the least **positive** sufficient count.

| Width `k` | Least word updates | `ksRounds k` | Effect of lowering the builder parameter by one |
| --- | --- | --- | --- |
| 0, 1, 2 | 0 | 1 | Same circuit. A zero-update formula suffices. |
| 3 | 1 | 1 | Same circuit. The one update matters. |
| 4, 5 | 2 | 2 | One update misses a carry. |
| 6 through 9 | 3 | 3 | Two updates miss a carry. |
| 10 through 17 | 4 | 4 | Three updates miss a carry. |
| 18 through 33 | 5 | 5 | Four updates miss a carry. |

The kernel proves `ksAdd n 3 0` correct and refutes `Implements` for `ksAdd 2 4 1`. With shares (15,0), (1,0) and a zero tape the decoded value is 8 and the sum is 0. The guard `overflow` tests the two counts on actual circuits for one through three shares and widths 0 through 19. The smaller parameter passes exactly through width three. For arbitrary positive share counts, place the two words in the first shares and put zeros elsewhere. The execution invariant in `run_loop` does not use the width bound. `run_add` first uses it in its final call to `add_eq_xor_ksG`. Thus the same witness applies by inspection (D). A circuit-level converse for all parameters is **not proved** here.

At zero shares both input decoders and the output decoder return zero. The kernel example even proves `Implements` for `ksAdd 0 k R` for every `R`. No positive-width nonzero secret has such an encoding. With one share every secret is representable and the conversion passes the share through. At zero and one share the order `n - 1` is zero. At width zero there is a single word. All value observations then agree, even with random ports. At width one addition equals XOR. At width two the initial AND already provides the carry used by the sum.

### Simulation and observations

`MaskedCircuit.toGadget (wordInterp k)` uses `Option (Wire c.inputCount c.size)`. Every share input, random input and gate result is available to a probe. The extra `none` gives the default value. Output positions select wires. A probe on a selected wire may also occur in the internal set. SNI charges output positions separately. PINI uses a set of output indices.

For each local transfer let `b = P.card` and `o = O.card`. The region consists of the added gates and the allocated random ports. Assume `b + o < n`. The bounds concern the cardinalities of requested sets.

| Transfer | Requested inputs | Why the bound is sufficient |
| --- | --- | --- |
| `KS.sim_gen` | `X.card ≤ b` on propagate, `Y.card ≤ b + o` on generate | The XOR keeps the requested generate indices. The ISW transfer charges its propagate requests to product probes. The witness for `Y` contains `O`. |
| `KS.sim_prop` | `X.card ≤ b` on propagate | The second ISW product requests refreshed shares. The first ISW transfer handles those as outputs. Its other operand is constant. The shift is local to each share. |
| `sim_loop`, `sim_finish` | The loop needs at most `b` propagate and `b + o` generate shares. The finish allows `b + o` for each word. | The final XOR also requests indices of the original propagate sharing. |
| `KS.sim_add` | `X.card ≤ b + o`, `Y.card ≤ b + o` on the two operands separately | The initial product has the ISW transfer. The initial XOR preserves the share index. There is no bound of `b + o` on the union in this theorem. |
| `add_all`, `convert`, `ksCgvA2B_isSNI` | At most `b + o` accumulator shares and `b` remaining arithmetic shares. At most `b` arithmetic shares in the complete conversion. | A resharing charges its single input only for a probe in its region. `secure_top` counts raw input probes and the remaining probes together. Taking the image of the output positions cannot increase the count. |

The calls supply lists of length `n`. `Known` requires valid wires determined by coordinates below `base + s.nextRand`. The standalone proof uses `known_shares`. The chain in `KSConversion.lean` 65 to 83 preserves old known wires and uses the known outputs of `reshare` and `sim_add`. The constant gates give zero and all ones for every valuation. The `Step` equations preserve them and advance the random counter. The available space is one pair count for `sim_gen`, two for `sim_prop`, and `ksAddRand n R` for `sim_add`. The calls split the probe region before passing requested sets backwards. The disjoint probe counts and union bounds establish the strict inequality at each call.

`ksAdd_isNI` holds independently of correctness for the chosen parameter. `ksSecAdd_isProbingSecure` and `ksCgvA2B_isProbingSecure` protect against `n` probes with `n + 1` shares, under the Boolean and arithmetic input encodings respectively. For the one-input, one-output conversion, `IsSNI.isPINI_each_order` gives `ksCgvA2B_isPINI n k t` for all `t`. If `P.card + A.card ≥ n`, the simulator can select all indices outside the output set `A`. Their number is at most `P.card`. The resulting agreement covers the whole input. Raising `t` beyond `n - 1` adds no probing protection.

### Counts and comparisons

Use natural subtraction. Let `R = ksRounds k`, `p = n * (n - 1) / 2`, `m = 3 * R - 1` and `A = 6 * n ^ 2 + n + 1 + (R - 1) * (9 * n ^ 2 - 3 * n)`. The initial and final products plus three per full round give `m`. Each addition includes an all-ones gate. The standalone circuits each include one zero gate.

| Circuit | Gates | Random words | `xorNonlinearCount` |
| --- | --- | --- | --- |
| `ksSecAdd n k` | `A + 1` | `m * p` | `m * n ^ 2` |
| `ksCgvA2B n k` | `(n - 1) * (2 * n + A) + 1` | `(n - 1) * (n + m * p)` | `(n - 1) * m * n ^ 2` |

The last column counts word operations outside the XOR-affine basis. The product code uses AND for them. A width-zero random word has one possible value. Declared counts still include those words.

| Shares | Adder at widths 0 through 3, gates / words / nonlinear | A2B at the same widths |
| --- | --- | --- |
| 0 | 2 / 0 / 0 | 1 / 0 / 0 |
| 1 | 9 / 0 / 2 | 1 / 0 / 0 |
| 2 | 28 / 2 / 8 | 32 / 4 / 8 |
| 3 | 59 / 6 / 18 | 129 / 18 / 18 |

`ksSecAdd_size_le` requires `n ≥ 1`. The conversion upper bound `11 * n ^ 3 * (Nat.clog 2 k + 1) + 1` includes zero shares. In `Bounds.lean` the kernel bounds the adder between 3 and 18 times `n ^ 2 * Nat.log 2 k` for `n ≥ 1, k ≥ 2`. It also proves `ksCgvA2B_two_cost`. At two shares `logA2B` saves `2 * R + 3` gates and `3 * (R - 1)` words, with the same correctness, SNI and PINI guarantees.

`IsThetaAtTop` casts both functions to real values and uses Mathlib's `=Θ[atTop]`. The two eventual upper bounds follow from `isThetaAtTop_iff` and `isBigOAtTop_iff`. For positive widths `Nat.log 2 k` is the floor of the binary logarithm. It is zero at 0 and 1. The proof of `growth` bounds `a + b * (R - 1)` by `2 * (a + b) * Nat.log 2 k` from width two. Twice the count bounds the logarithm. For fixed `n ≥ 2` the slopes are `(n - 1) * (9 * n ^ 2 - 3 * n)` and `3 * (n - 1) * p`. Both are positive. For `n ≤ 1` the conversion always uses one gate and zero words.

`ksSecAdd_size_lt_secAdd_iff` assumes `2 ≤ n`. `ksCgvA2B_size_lt_cgvA2B_iff` includes this condition on the right. In both cases the winning widths at `n ≥ 2` are 3, 5, 8, 9, all widths at least 11, and 10 only at two shares. At width ten the two-share counts are 118 against 121 gates for addition and 122 against 125 for conversion. The three-share counts are 275 against 271 and 561 against 553. At one share and width seven the adders use 21 and 22 gates. Extending the adder's criterion unchanged to one share would fail.

The compiled guard `checkCosts` constructs both circuits, checks both builders and compares all six counts with the closed forms. It compares conversion sizes at zero through four shares and adder sizes at two through four shares. Widths are 0 through 12, 16, 17, 18, 31, 32, 33 and 34. This covers both sides of every change in the strict comparisons.

### The refresh in the propagate step

`fixedISW` in `Refresh.lean` fixes the second argument of the library ISW gadget to the values of `onesShares`. It keeps all ISW ports and intermediate wires. The kernel proves `fixedISW_isSNI` at order `n - 1` and `fixedISW_refresh` for every `n,k`. The latter proves preservation of the XOR secret and uniform output over its sharings for each fixed input. The proof uses `iswMul_isSNI`, `iswMul_implements` and `IsSNI.hasUniformOutput_xorRefresh`. At zero shares the constant sharing also decodes to zero.

There is an output identity by inspection (D). In `iswPairsM`, for `i < j`, the forward entry is `rᵢⱼ`. The reverse entry is `rᵢⱼ XOR aⱼ` for `i = 0` and `rᵢⱼ` otherwise. The diagonal contributes `a₀` at zero and zero elsewhere. Thus each output is its original share XOR the incident pair masks, as in `fullRefreshM` with the same pair order. The intermediate wires differ. Output equality alone cannot transfer a probe proof.

| Refresh alone | Gates | Random words | Established security |
| --- | --- | --- | --- |
| Fixed ISW, constants supplied | `3 * n ^ 2 - 2 * n` | `p` | `(n - 1)`-SNI |
| `fullRefresh` | `n * (n - 1)` | `p` | `(n - 1)`-SNI |
| `refreshThree` | 4 | 2 | 2-SNI at every width |
| `ringRefresh` at four or five shares | 8 or 10 | 4 or 5 | 3-SNI or 4-SNI at every width |
| `fourRefresh` | 18 | 3 | 3-SNI for `k ≥ 2` |

The paired XOR design saves `2 * n ^ 2 - n` gates per full round. At three shares the fixed product uses 21 gates and three words. At four shares it uses 40 gates and six words. The cheaper `refreshMasks` has a different contract. `refreshMasks_three_not_isSNI` excludes 2-SNI at positive width.

The kernel proofs `propagate_implements` and `propagate_isSNI` accept any correct XOR refresh with SNI at order `n - 1`. The network shifts each share, refreshes that operand and multiplies it with the original input. It keeps the input, shift and component wires. The proof uses `Network.isSNI` and the single-use condition as in `squareRefresh`. The examples specialize both properties to `fullRefresh` and `refreshThree`. The guards for the concrete builder `viaFull 2 4 1` evaluate correctness and 1-SNI at 12 gates. The original `ksPropM` costs 18 gates with constants supplied at two shares.

The last round already omits the propagation update. For every earlier shift `d` with `R ≥ 2`, `2 * d ≤ 2 ^ (R - 1) < k - 1`. A vanishing shift cannot justify another omission. Removing a refresh preserves the decoded product algebraically. The original negative guards concern one isolated update. They leave security of a complete modified circuit open.

### Evidence in the original tests

* `KS.lean` 20 to 31 evaluates exhaustive correctness and NI for (2,1), (2,2), (2,3) and (3,1). Lines 33 to 52 use a bijection on functions to enumerate 65,536 and 4,096 inputs for (2,4) and (3,2). Each uses the tape `2 * j + 1` reduced to the width. Two additional pairs per instance are explicit. Full input and tape counts are `16 ^ 9` and `4 ^ 12`.
* Lines 54 to 58 prove the two Boolean equalities by `(fastIsNI_iff _ _).mpr` applied to `ksSecAdd_isNI`. In particular, “proved” is correct for `fastIsNI (ksSecAdd 2 4) 1 = true`. These are kernel examples. They give no timing for exhaustive enumeration.
* Lines 60 to 78 check the actual shifted step on two shares. They accept the refreshed step at width four. The two explicit `!fastIsNI` guards reject the unrefreshed step at widths four and two. The unrefreshed step passes at one. The adder at width two never calls this step.
* Lines 80 to 83 check builder success and costs for zero through three shares at widths 0 through 6 and 9. The random count comparison follows by definition. The builder checks the allocation counter independently.
* Test `KSConversion.lean` evaluates correctness, SNI and PINI at order `n - 1` for (0,2), (2,0), (1,2), (2,1) and (2,2). Builder and cost checks cover zero through four shares at widths 0 through 6, 9, 10, 11 and 18. The 10 by 132 grid compares formulas. The final guard constructs conversions for two through four shares at widths 3, 5, 8, 9, 10, 11, 16 and 18. It checks both outcomes at ten.

### Proof hygiene and first-pass follow-up

In a local profiler run, the `refine` in `ksSecAdd_xorNonlinearCount` took about 0.9 seconds. The other modules showed no comparable single tactic in that sample. The finite `decide` in `small_width` at `KSComparison.lean` 76 to 77 ranges over `Fin 11`. Its isolated statement used 128 of 200,000 heartbeats. I found no decision near the limit or naming problem in the eight modules.

`CGV14/Ripple.lean` 130 and 225 supply the two reusable lemmas. I checked the shift application in `Refresh.lean` and the following replacement proof for `join_keep` in a scratch file. It retains the extra coverage argument.

```lean
  have hk : Fixed base s K := fun j hj => hx j (hK j (Finset.mem_toList.mp hj))
  have h := h₁.next h₂ hk (hC.trans (Finset.union_subset_union Finset.subset_union_right
    Finset.Subset.rfl))
  refine h.mono Finset.Subset.rfl ?_
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  grind
```

`CGV14/Conversion.lean` 147 to 202 and 291 to 312 repeat the structure of `top`, `run_conversion` and the final SNI proof. The execution helpers there are private and specific to `cgvA2B`. A shared lemma could take the region transfer, the bound on `D` and its inclusion in the input shares. The new `add_all` already reuses the existing resharing and transfer results.

The findings table covers the outstanding items from [the first review](P2.md). The following edits address the other findings.

* The composition overview gives the shared intermediate value, cites `ni_after_sni` and credits `IsNI.comp_isSNI_tight`. The uniform rule now requires the joint law of independent uniform sharings and a surjective encoding. `Seq.lean` lists all four transfer names. The report adds counts and multiplies tape cardinalities.
* `LogA2B.lean` restricts the negative NI claim to `k ≥ 2`. The claim about a compulsory extra stage word is gone. The separate counting argument for uniform preprocessing remains in the earlier review.
* The report limits the size formulas to positive widths or the tested widths. It gives 10 gates for `goubinA2BOneRand 0`. The earlier guard gives 14 for `evenA2B 0`. The report distinguishes proofs from evaluations at widths two and three and specifies both substitution tests.
* `evenB2A_valAt_of_shl` now describes the disjunction correctly. `evenB2A_except_input` in the first review proves the indexed form. `TwoShare.lean` describes distributions and names the second output in the SNI criterion.
* The `secAdd` recurrence and initial gate are correct. Its conjectured 1-PINI failure is restricted to positive widths and at least two shares. The three costs at (3,3) are measurements of the named circuits. The text makes no optimum claim.

### Earlier results and scope of the contribution

**V** below refers to the local text read here. A research note is a secondary source. Its original evidence grades appear where relevant. **M** marks recollection. **D** marks my comparison with the Lean results. I opened no external paper.

| Earlier work | Comparison |
| --- | --- |
| **V**, `Carry.lean` 34 to 37. Kogge and Stone (1973), Jungk, Petri and Stöttinger (TCHES 2018, Algorithm 1) | The library attributes the doubling recurrence and round convention to these sources. **D** The recursion predates these circuits. The masked execution invariant and the treatment of the last update concern this builder. |
| **V**, research note 02, row 8 and §12. Coron, Großschädl and Vadnala (CHES 2014) | The note reports a hand probing proof and a quadratic recursive conversion. The share restriction `n ≥ 2t + 1` has search-result support only. **D** `CGV14/Program.lean` 32 to 39 identifies the local comparator as the simple chain of `n - 1` additions. The prefix substitution keeps its cubic dependence on shares. The comparison theorem only covers that chain. |
| **V**, note 02, row 9 and §4. Coron, Großschädl, Tibouchi and Vadnala (FSE 2015) | The note reports first-order logarithmic A2B and secure addition by hand, with three words from search results. HOME checked first-order probing. **D** P2 proves NI for the adder and SNI for the conversion at every share count. The exact FSE wire sequence and accounting remain unverified. |
| **V**, note 02, rows 14 and 16. Barthe et al. (Eurocrypt 2018) and Schneider, Paglialonga, Oder and Güneysu (PKC 2019) | The closest precedent uses NI prefix adders via maskComp and a hand SNI proof of the simple cubic A2B, Lemma 4, in a modular construction with `2 ^ w > 2p`. The latter paper gives an adapted quadratic SNI conversion with `n = t + 1` and cost `O(n ^ 2 * log k)`. **D** P2 works modulo `2 ^ k`, counts every word gate and random word separately and checks the complete simulation in Lean. |
| **V**, note 02, row 21, search results and abstract. Bronchain and Cassiers (TCHES 2022) | The note reports bitsliced PINI conversions and addition for each order. **M** These are algorithm-level PINI arguments. **D** The present conversion derives PINI from SNI. Its two-input adder has an NI theorem. The bitsliced cost tables were unavailable. |
| **V**, note 02, §3. Bache and Güneysu (Applied Sciences 2022), Liu et al. (TCHES 2024) | Bache and Güneysu compare pipelined HPC2 implementations of three prefix adders, Kogge-Stone, Sklansky and Brent-Kung, with glitch protection. Liu et al. report PINI hardware A2B using HPC gadgets. The costs include random bits or cycles. **D** The present word gates and random ports measure a different quantity. |
| **M** Ishai, Sahai and Wagner (2003), Barthe et al. (CCS 2016), Cassiers and Standaert (TIFS 2020), Goudarzi, Prest, Rivain and Vergnaud (TCHES 2021) | **M** These works cover masked products, SNI, PINI and the one-input, one-output implication. **D** The step to every order here uses the existing `IsSNI.isPINI_each_order`. The exact transfer budgets are specific to this program. |
| **V**, notes 01 §§2 to 4 and 02 §4. HOME, Coco, CheckMasks, EasyCrypt, cslib-frontier and FreeHold | HOME checks fixed orders. Gigerl, Primas and Mangard (ACNS 2023) include a four-bit order-two A2B with Coco. CheckMasks covers B2A instances. The notes record proof-assistant results for multiplication, refresh and composition. The Lean ABY3 conversions concern a party's view. **D** These results do not establish the all-width, all-share wire theorem for this circuit. |

**D** I know no earlier exact counterpart for the `KS.sim_gen`, `KS.sim_prop` and `KS.sim_add` statements, the Lean security proofs for these two programs over all share counts and widths, their exact gate, nonlinear and tape counts, the two fixed-share growth statements for this implementation, or the width-ten exception. The search of this project found no earlier proof-assistant proof of an arbitrary-order masked A2B in this wire model. Its coverage is limited by the sources listed in the notes.

## Improvements

1. Give the refresh a builder transfer with the same internal-probe bound as `sim_prop`. Instantiate it with `fullRefreshM` and the three-share design. This would save gates at every full round and one random word per full round at three shares. Recompute the comparisons including the all-ones gate that the new program can omit.
2. Preserve the requested indices in the adder transfer. State `Y ⊆ O ∪ Y₀` with `Y₀.card ≤ P.card` for the generate operand. The witness at `KSRound.lean` 105 already has this form. Carry that information through the loop and finish to support composition with a refresh on one operand.
3. Factor the decoded prefix formula out of `run_add` before applying the width bound. A genuine zero-update branch can use the initial generate word at widths up to two. The word equivalence in `Bounds.lean` gives the exact arithmetic condition. State the circuit converse for positive share counts and check the new branch's NI and costs separately.

## Not examined

I did not repeat the coordinator's full build, audit or declaration comparison. I inspected the original guards from source. I did not rerun the original test modules, review later passes, open external papers or examine glitch and transition leakage.

## Not done and open points

The converse for every actual `ksAdd` circuit with positive share count, equality of both refresh outputs on every common tape, and transfer for a replacement refresh inside the complete builder are **not proved** in this review. PINI of the two-input adder, security after deleting a refresh from the complete adder, optimal costs and a depth theorem are **not proved** here. The review adds no library declarations.

## Sources

* **V** means full local text read in this session. It includes `README.md`, `Masking.lean`, `docs/research/README.md`, research notes [01](../research/01-formal-verification-of-masking.md) and [02](../research/02-conversion-algorithms.md), the direction report, the first review, `Masking/Gadgets/KoggeStone/Carry.lean`, all eight second-pass modules and both original second-pass tests.
* I also used the changed portions of the seven first-pass modules, the named declarations of `MaskedCircuit`, `CGV14`, `Network`, `MixedPINI`, `FastCheck`, `Mult.lean`, `Linear.lean`, `ThreeShares.lean`, `Refresh4/Four.lean`, `Refresh4/Ring.lean` and `Complexity/Asymptotics.lean`, and relevant sections of the helper report, the mixed PINI direction, the prefix conversion direction and research note 03.
* **M** means memory. The literature table marks these statements individually.
* **D** means a derivation or comparison in this review. The two review modules separate kernel theorems and examples from compiled guards.

## How to check

I ran both module builds and profiled the eight individual source files. The last two commands reproduce the focused timing checks.

```text
lake build MaskingTest.Review.P2b.Bounds
lake build MaskingTest.Review.P2b.Refresh
lake env lean -Dprofiler=true -Dprofiler.threshold=10 Masking/Explore/PINIConv/KSCost.lean
lake env lean -Dprofiler=true -Dprofiler.threshold=5 Masking/Explore/PINIConv/KSComparison.lean
```

For the heartbeat measurement I imported `Mathlib.Util.CountHeartbeats` and `Masking.Explore.PINIConv.KSComparison` in a scratch file. I used `#count_heartbeats in` on an `example` with the `Fin 11` statement and `by decide` from `small_width`.

## Deviations from the rules

None.
