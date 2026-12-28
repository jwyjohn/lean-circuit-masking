# Verdict

**Accept with corrections.** The correctness, cost and positive probing security results hold for the Lean circuits in their stated ranges. Several descriptions overstate those results. Item 1 is a verified reconstruction. Its correspondence to the FSE 2015 algorithm remains open. I reviewed the published negative result at the level of its statements and test assertions.

# Findings

Gadget paths below are relative to `Masking/Gadgets/`. The report is `docs/directions/C2b.md`.

## Wrong

1. **The final wire has a separate invariant.** The comments in `KoggeStone/Blocks.lean:13,205` say every new wire satisfies `KS.OneShare`. Both `KS.run_final` there and `KS.run_body` in `KoggeStone/A2B.lean:40` give a disjunction. The final wire has the fixed value `(a + b) ⊕ b`. For widths of at least two it depends on both shares. `OneShare.sameDist` would make its distribution depend on at most one. Change both comments to say that the proof maintains `KS.Good` up to the final XOR. It handles that XOR by the output equation.

2. **Two gate counts omit a lower bound.** In `TableA2B/CoronTchulkine.lean:19,35,95`, `ctA2B_size` requires `1 ≤ n`. I proved in Lean from `Tab.run_ctBody` that zero chunks cost `3 * 2 ^ c + 7`. At `c = 1` the circuit has 13 gates. The header gives 11. In `KoggeStone/Circuit.lean:14`, the Goubin formula requires `1 ≤ k` by `goubinA2B_size` in `Goubin.lean:908`. I evaluated 10 gates at width zero. The formula gives 5. Add the two respective hypotheses to the module headers. The report gives the correct table bound.

3. **The Debraize claims extend beyond the parameter range.** See `TableA2B/Circuit.lean:38,203`, `TableA2B/DebraizeCorrect.lean:19`, report line 95 and `MaskingTest/Gadgets/TableA2B/Eval.lean:75,79`. The two main theorems assume `c ≥ 1` and `n ≥ 2`. I proved in Lean that `debraizeA2B` satisfies `Implements` whenever `c * n = 0`, including `(0, 1)`. The word type has one value. Probing security is also automatic at that width. The negative correctness guard covers only `(1, 1)`. I confirmed that case with `!decide (Implements …)`. State the proved range for both results. Label the one-chunk failure as an evaluation at `c = 1`. Give `c = 1` in the two test comments.

4. **The general NI claim needs nonempty randomness.** `KoggeStone/NonInterference.lean:11,17,24` and report line 40 describe every gadget with this output. `not_isNI_one_of_a2b_output` takes one input and one output with two shares each. It fixes the first output share and requires `[Fintype R] [Nonempty R]`. I proved in Lean that every gadget of this shape with finite empty `R` satisfies `IsNI G 1`. Both counts in `SameDist` vanish and the output hypothesis is vacuous. At width one the formula reduces to `a`. State the shape, the finite nonempty randomness type and `k ≥ 2` in both places.

## Misleading

5. **The completion claim exceeds the source check.** Report line 12 declares all three items complete. Lines 15, 92 and 115 disclose the missing comparison. Item 1 specifies the first-order algorithm of Coron, Großschädl, Tibouchi and Vadnala. `KoggeStone/Circuit.lean:20,25` attributes the internal gate sequences, initialization and finalization to this project. Matching operation counts leaves gate order and mask use open. Mark item 1 as a verified reconstruction with source comparison outstanding. Attribute the bounds and security proof to `ksA2B`.

6. **The corrected table address is ambiguous in the comment.** In `TableA2B/Steps.lean:121`, `Tab.low_wordA` gives `low c ((x >>> (c * i)) - w)`. Taking chunk `i` of `x - w` can give a different value. Lean confirmed 1 and 0 respectively for `c = 1`, `n = 2`, `m = 0`, `i = 1`, `x = w = 2` and `b = 0`. Write “Subtract the low chunk of `w` from chunk `i` of `x` modulo `2 ^ c`.”

7. **The Debraize prose exceeds the cited statements.** `TableA2B/Debraize.lean:20,30,383` and report line 86 describe the full address. `Tab.secondAddress` at line 161 denotes only part of it. `Tab.run_debraizeBody` asserts existence of a wire with that value. The final proposition states `¬ IsProbingSecure … 1`. Use the qualification “without the carry” consistently, as in report line 77. Label the distribution discussion as an explanation. In `TableA2B/DebraizeCorrect.lean:15` and report line 80, remove the claim that masks are the only cause. `debraizeA2B_implements` establishes decoding correctness. It makes no claim about uniqueness of a cause.

## Weak

8. **The AND count relies on inspection.** `KoggeStone/A2B.lean:103`, `KoggeStone/Blocks.lean:14` and report line 34 describe `ksA2B_xorNonlinearCount` as an AND count. `Masking/Complexity/Measures.lean:285` counts `!op.IsXorAffine`. That predicate also selects OR, negation, addition and subtraction in `Masking/Circuit/Basis.lean:127`. Only AND qualifies among the operations in this circuit. State the predicate and this fact. A direct `countOps` equality for `.and` would certify the interpretation.

9. **The report omits a prior verification.** Report lines 44 and 103 compare `ksA2B` with Goubin and disclaim priority. Cite Goubin's CHES 2001 conversion and Gao, Xie, Song and Chen's HOME check of the FSE 2015 conversion at order one. The local evidence is `docs/research/02-conversion-algorithms.md`, sections 2 and 4. Distinguish the HOME benchmark from the Lean theorem quantified over word sizes. Credit Kogge and Stone (1973) as in `KoggeStone/Carry.lean:34`.

10. **The table variant needs a precise label.** Report lines 47 and 55 call `ctA2B` the corrected method. `TableA2B/Circuit.lean:20,147` identifies and builds one table. The local research note distinguishes Debraize's correction from the one-table improvement in section 2, rows 3 and 5. Name the variant “Debraize's corrected and improved one-table version of Coron and Tchulkine, as presented in VB21, Algorithms 3 and 4.” Give the same reading scope in the module and report. The module says “full text” at line 17. Report line 113 records pages 1 to 14.

## Cosmetic

11. **Two helpers repeat generic lemmas.** `KS.bind_eq` in `KoggeStone/Track.lean:129` and `Tab.bind_eq` in `TableA2B/Exec.lean:82` have the same statement and proof for every signature. Share one `BuildM.bind_eq`. Replace `sub_swap` in `TableA2B/Steps.lean:56` with `sub_right_comm`. I checked that specialization on `BitVec k` in Lean.

12. **The gate test repeats the enumeration.** In `MaskingTest/Gadgets/KoggeStone/Eval.lean:44`, `leakingGates` calls `counts x` inside the loop over gates. Each call already computes all gate histograms. Compute the array once per secret and reuse it across gates, as `MaskingTest/Gadgets/TableA2B/Eval.lean:48` does.

# Checked and found correct

* Each builder has one input and one output with two shares each. Order one is below the share count. The zero vector inhabits each randomness type. `KS.sharingEquiv` gives one sharing per second share. Width one has two secrets. `MaskingTest/Gadgets/TableA2B/Instances.lean` covers all three circuits at 32 bits and Debraize at two bits.
* `carry_eq_ksG_xor` connects the doubling recursion `ksP`, `ksG` to `BitVec.carry` (M, Kogge and Stone). `ksRounds` suffices for `add_eq_xor_ksG`. The gate counts give `7 + 28 * (ksRounds k - 1) + 18`. Both asymptotic statements use `Nat.log 2 k`. I evaluated 25 gates at widths zero and one. The counts for `ksA2B` and Goubin were 137 and 135 at 26 bits, then 137 and 140 at 27 bits.
* The `ksSecShift`, `ksSecAnd` and `ksSecXor` proofs assume the stated mask layout. `KS.OneShare.sameDist` uses a permutation of the three random words. `Tab.Safe` compares distributions over the second share and one random word. Both proofs reach `IsProbingSecure` via `isProbingSecure_one_of_wire` with uniform arithmetic sharings (M, Ishai, Sahai and Wagner, 2003). NI uses simulation on fixed inputs (M, Barthe et al., 2015 and 2016). Each concrete NI theorem requires at least two bits.
* `tableInterp` delegates word operations to `wordInterp`. `tableInterp_lookup` and `Tab.HasTable.lookup` select `addr.toNat % 2 ^ d` from `2 ^ d` entries. Each entry, address and result is separately observable. One read costs one gate. `Chunk.low` and `rep` model reduction and the shift-and-add loop. `CtInv` and `DebraizeInv` track the remaining arithmetic value and collected bits through program traces. The circuit gate counts follow from `run_ctBody` and `run_debraizeOutput`.
* The `_buildOk` theorems check the actual bodies. `ksA2B`, `ctA2B` and `debraizeA2B` allocate three, one and two random words respectively. Each `_output` theorem fixes both shares for every input and random vector in range. Each `_implements` theorem decodes the identity.
* I reran the Kogge-Stone guards, the five corrected table cases and the instances module. `check1` runs 20 trials per width from 0 through 33. The histograms exhaust the stated small cases. They cover gate outputs for Kogge-Stone and include inputs for the tables. The two negative security guards compare exact nonempty lists. The NI claims have proofs and no separate evaluation.
* Public gadget names follow the Goubin conventions. I found no new `set_option`. Single-threaded Lean checks of `Blocks`, `A2B`, `Arith`, `Steps`, `CoronTchulkine` and `DebraizeCorrect` each took under three seconds here.

# Improvements

1. Compare the FSE pseudocode with the emitted program instruction by instruction. Record the random inputs, mask reuse, shifts and final partial round. Give a correspondence proof that covers intermediate wires.
2. Prove that the output map sends a uniform arithmetic sharing to a uniform Boolean sharing. Use `KS.sharingEquiv`, `xorSharingEquiv` and the common output equation. This gives a precise input distribution for a following gadget.
3. Prove weighted costs with separate prices for reads and random words. With read price `L` and unit cost for other gates, the corrected table target for `n ≥ 1` is `3 * 2 ^ c + (18 + L) * n + 5` before randomness. Compare the three circuits at equal word widths.

# What you did not examine

I worked offline. I used the repository notes for literature claims. M marks comparisons from memory. I did not verify the paper texts, priority or the order in which the agent ran tests. I reviewed the statements, ranges and test assertions for the published negative result. I did not reproduce the attack or independently recompute its wire lists. I relied on the coordinator for the full build, axiom audit and declaration comparison. I sampled timings without profiling every declaration.
