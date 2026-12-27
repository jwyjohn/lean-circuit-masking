# C2a independent review

## Verdict

**Accept with corrections.** Lean proves correctness and `(n - 1)`-SNI for both conversions. It proves correctness and `(n - 1)`-NI for the adder, which fails 1-SNI for positive share counts and word sizes. Items 1 and 2 meet the mathematical requirements. Item 3 covers Goubin's word recurrence and the simple cubic A2B. I found no false main theorem. The report needs corrections on scope, simulation and gate counts. I could not verify the original listings offline.

## Findings

### Wrong

1. **The explanation of A2B simulation omits direct input probes.** `docs/directions/C2a.md:67` says that the simulator needs an arithmetic share only for a probe in its sharing step. `CGV.sim_reshare` covers the new gates and random wires of that step. In `Masking/Gadgets/CGV14/Conversion.lean:304`, `cgvA2B_isSNI` uses `raw ∪ D`. The set `raw` accounts for direct input probes. I checked input wire 0 of `cgvA2B 2 2` in Lean. Changing the shares from `[0, 0]` to `[1, 0]` changes its histogram from `[256, 0, 0, 0]` to `[0, 256, 0, 0]`. This probe lies outside every resharing step. Replace the explanation with “The simulator reads directly probed input shares. For the remaining probes it can request each arithmetic share whose resharing step contains a probe. Output probes alone require no input shares within the SNI bound.”

### Misleading

2. **The completion claim needs to identify the adder.** `docs/directions/C2a.md:11` says all items are complete. `Masking/Gadgets/CGV14/Program.lean:73` defines `secCarryM` on whole words. `secAddM` calls ISW once for the generate term and once per carry round. Each shift propagates carries by one bit. `CGV.run_carry` relates the decoded result to `goubinU`. Lines 100 through 112 of the report acknowledge that the separate bit-at-a-time ripple-carry circuit is absent. Name the word algorithm and the simple A2B in the status and results table. Mark the bit-at-a-time listing and comparison with the original papers as outstanding. The task sets a quadratic gate target for addition and gives no cost bound for A2B.

3. **The Coron bound needs the scope of the gate count.** In `Masking/Gadgets/Coron17/HighOrder.lean:60`, `coronGates_add_coronRand` and `coronGates_le_coronOps` concern `coronCM`. The full circuit includes one constant. At `n = 1`, its size is 1 and `coronOps 1 = 0`. At `n = 2`, using the full size in the sum gives 12 against 11 operations. I proved the following identity in Lean for every `n, k`. Use it for the full circuit. Label both comments and the `coronGates_isTheta` row in `docs/directions/C2a.md:28` as counts for `coronCM`.

   `(coronB2A n k).size + coronRand n + coronSelect n = coronOps n + 1`

4. **The proved statistic counts several operation types.** `docs/directions/C2a.md:50` and `Masking/Gadgets/CGV14/Conversion.lean:215` describe an exact AND count. `secAdd_xorNonlinearCount` counts operations satisfying `!op.IsXorAffine`. This includes `.neg`, `.or`, `.add` and `.sub` as well as `.and` in `Masking/Circuit/Basis.lean:127`. `secAddAnds_eq` simplifies a number. The AND interpretation agrees with the program by inspection. I also checked the two counts in Lean for `0 ≤ n ≤ 4` and `k ∈ {0, 1, 2, 4}`. State the proved result as `(secAdd n k).xorNonlinearCount = n ^ 2 * k` for `1 ≤ k`. Identify the AND interpretation as an inspection of the emitted operations, or prove the count with a predicate selecting only `.and`.

5. **The module comments omit the simulation bounds.** In `Masking/Gadgets/CGV14/Simulation.lean:15` and `CGV14/Composition.lean:16`, state `|P| + |O| < n` for `sim_isw` and `sim_secAdd`. State `|P| + |O| < n + 1` for `sim_reshare` and `sim_a2b`. With all outputs visible, their XOR gives the shared value. Lean confirmed that `cgvA2B 1 1` satisfies 0-SNI and fails 1-SNI. In `Coron17/Simulation.lean:13`, specify that `simulate_cm` covers calls with at least two shares. `Secure` bounds the input set only below the share count.

6. **The tests compare distributions.** In `MaskingTest/Gadgets/CGV14/OneProbe.lean:37,54,58`, `local1`, `ni1` and `outputs1` describe dependence of wire values. With all masks zero, output share 1 of `cgvA2B 2 2` changes from 0 to 1 on the inputs in finding 1. Lean gave the same histogram `[64, 64, 64, 64]` for both inputs. Say “the distribution of the wire value” in each comment and in `Masking/Gadgets/Coron17/Simulation.lean:197,267` for `two_match` and `simulate_two`. The permutation can depend on both inputs.

### Weak

7. **Public helpers need their input conditions.** In `Masking/Gadgets/CGV14/Program.lean:90`, `reshareM base z 0 a` returns `[a]` because natural subtraction saturates. `run_reshare` and `sim_reshare` use positive lengths. `cgvA2BM []` returns `[]` directly. Document `1 ≤ n` for `reshareM` and equal lengths for `xorSharesM`, which uses `zip`. In `Coron17/Program.lean:74`, require at least two entries for `compressM` and nonempty lists for `psiSharesM` and `groupM`. Lean accepted a singleton compression with the builder flag still true. Both indices become zero. In `Coron17/Execution.lean:78`, describe `Runs` as taking `l` inputs and returning `n` outputs. A branch uses different lengths. The execution lemmas supply the required lengths in the actual circuits.

8. **The novelty comparison needs the closest prior results.** The limited search claim in `docs/directions/C2a.md:113` is plausible. Specify the claim as kernel-checked statements for arbitrary share counts and widths for these exact programs. Cite the following comparisons beside it. The local evidence comes from `docs/research/02-conversion-algorithms.md`, rows 8, 12 through 14 and 16, and its verification table. See also `docs/research/01-formal-verification-of-masking.md:147,148`.

   * Coron 2017 already gives the SNI argument. Compare CheckMasks (Coron, ACNS 2018) at selected share counts, HOME (Gao et al.) for fixed-order probing, and Coco for fixed-width A2B. Distinguish those checks from induction over `n`. Credit BCZ 2018 and the existing Lean `BCZ.couple` for the related recursion and proof method.
   * Barthe et al. (EUROCRYPT 2018, Lemma 4) use NI adders in a simple SNI A2B for a different modulus. Schneider, Paglialonga, Oder and Güneysu (PKC 2019) give SNI for an adapted quadratic A2B. These are relevant precedents for the security claim. Neither comparison establishes equality of circuits.
   * **M (memory).** The shift and generate terms match Goubin's carry recurrence (CHES 2001). One fresh mask per unordered pair matches the ISW multiplication (CRYPTO 2003). Charging only internal probes to the input budget matches SNI as defined by Barthe et al. (CCS 2016). Cite these where the report introduces `secAdd` and the simulation budgets.

9. **The new checks require explicit targets.** `MaskingTest.lean:5,6` imports only `Circuits` and `Security`. Neither imports the new tests. Keep the explicit targets in `docs/directions/C2a.md:145` and label them as required for C2a. In `MaskingTest/Gadgets/CGV14/Conversion.lean:20`, add guards for the adder's nonlinear count and both random counts against their closed forms. The current checks cover build flags, sizes and selected formula values.

10. **Some proof work repeats existing helpers.** `Coron17/Coupling.lean:42,49` reproves `ISW.xorSum_single` from `Masking/Gadgets/Mult.lean:529` with a zero-vector helper. Share the lemma in a common XOR module. `Coron17/HighOrder.lean:163`, `CGV14/Circuit.lean:106` and `CGV14/NotSNI.lean:98` repeat the extraction of one output from `Word.output_list`. Factor out the indexed equality. The adapted BCZ wire proofs have private predecessors. The new ISW execution proof supports arbitrary valid operand wires.

11. **Set membership proofs account for noticeable runtime.** In a single-thread profile of `Masking/Gadgets/CGV14/Composition.lean`, individual `tauto` calls took up to 1.75 seconds. `sim_carry`, `sim_secAdd`, `sim_addAll` and `sim_a2b` repeatedly expand unions for `Transfer.seq` and `Transfer.mono`. Replace these searches with explicit subset lemmas for the unions. The timing is local to this run.

### Cosmetic

12. **Correct the references and labels.** `Masking/Gadgets/CGV14/Transfer.lean:21` names a missing `CGV.Transfer.sameDist`. Cite `CGV.secure_top` in `Circuit.lean:81`. In `docs/directions/C2a.md:61,64`, give `cgvA2B_isProbingSecure` as `n` probes on `n + 1` shares under private additive encoding. Use the qualified name `CGV.secAdd_output_bit`. For `k = 1` the carry stays at its initial zero. In `CGV14/Conversion.lean:16`, call the `buildOk` results well-formedness checks. The `Implements` results give functional correctness.

13. **Distinguish source attribution from arithmetic.** `Coron17/Program.lean:130`, `HighOrder.lean:26` and `docs/directions/C2a.md:38` attribute five operations to the first right share. The recurrence proves the difference of two operations at an even level and three at an odd level for `n ≥ 3`. Attribute its interpretation to the specific passage in BCZ 2018 or label it as a derivation. The original 2017 paper has label S. In the report's source table, use a separate label for excerpts since line 122 reserves V for full texts.

14. **Name the deterministic case precisely.** `CGV14/Transfer.lean:246` calls the lemma `Transfer.linear`. It assumes zero fresh randomness and preservation of agreement. It imposes no linearity condition. Use `Transfer.deterministic`. The main circuit names and theorem suffixes follow the existing gadget conventions.

15. **Describe the search domain.** `MaskingTest/Gadgets/Coron17/Security.lean:11` and `MaskingTest/Gadgets/CGV14/OneProbe.lean:10` say that the checks examine every input and random value. A negative decision or a failing `List.all` can stop at a witness. Say “The checks range over all inputs and masks. They can stop when the result is determined.”

## Checked and found correct

* **Main statements.** Each `Implements` quantifies over all input shares and random tapes. The decoders are XOR and addition modulo `2^k` in the requested directions. The adder uses both `Fin 2` inputs. Every output port type is `Fin 1`. The build flags check wire validity, output lengths and actual random consumption. The three `randCount` equalities read the builder parameter.
* **Instances.** I instantiated all three security bounds and well-formedness results at `n = 3, k = 2` in Lean. The pairs of gate and random counts were `(42, 11)` for B2A, `(55, 6)` for addition and `(121, 18)` for A2B. This exercises recursion, a carry round and two additions. The positive-width cost formulas, the cubic upper bound and both Coron width-independence results agree with their statements. `coronOps_closed` applies from two shares.
* **Boundary cases.** At zero shares, empty lists decode only to zero. Each circuit has one constant gate. At one share both conversions return the input. Both cases give order zero. At width zero every word is equal. The two-share adder still has 13 gates and consumes one random word. At width one the encodings coincide. In `secAdd_not_isSNI`, one output forces a zero-input simulation yet its low bit depends on the inputs for every mask. This covers the whole output for `n = 1` and a proper subset for `n ≥ 2`.
* **Coron definitions.** `total_eq` identifies `Coron.total` with `xorSum`. `LastTrace`, `goubinWires`, `compressed` and `Item.Holds` give sufficient conditions to match gates. `shift` permutes masks by XOR. `padZero` and `turn` connect the refresh to `BCZ.couple`. `simulate_branch` returns `BCZ.SimulationAux`. The top proof discharges the port and mask conditions in `Sim`.
* **CGV definitions.** `PairValues` and `PairGate` describe the ISW table and gates. `entry` and `Agree` connect `run_isw` to `ISW.coupling` via `sim_isw`. The proofs use `pairMask` on allocated pairs and `pick` on lists of the stated lengths. `Past` and `Known` exclude dependence on future masks. `Transfer.seq` composes permutations. `secure_top` gives `SameDist`. Both probing corollaries use private encodings.
* **Evaluations.** Both `Conversion.lean` test files and the CGV `outputs1` guards passed on rerun. The Coron table guards compare `coronOps` and `coronRand` with literals. At `n = k = 2`, Coron uses `decide` for correctness and 1-SNI and `!decide` for 2-SNI. CGV uses `ni1` for both circuits, `!outputs1` for addition and `outputs1` for conversion. The base-four digits cover every input and tape. `small` gives nine and three candidate sets. `wires` gives 31 and 35 wires including random inputs. The omitted `none` wire is constant. Transitivity justifies the representative check. The report correctly labels this equivalence as informal. I found no local `set_option`.

## Improvements

1. Map the original listings to the builder calls and prove the correspondence. Account for parity selection, the shared zero gate and the reuse of the XOR layer. Give the bit-at-a-time adder its own circuit and cost.
2. Formalize the recursive CGV14 A2B with `Expand`. State the admissible share counts. Prove its quadratic gate bound, correctness and security for the same probe model.
3. For `n ≥ 1`, prove that uniform masks give a uniform distribution over the output sharings of the decoded secret for each fixed input sharing. Use correctness, surjectivity of decoding and the joint distributions of every set of `n - 1` outputs from SNI.

## What you did not examine

I reviewed commit `43fe093` offline. I could not verify the original papers, slides, Lisp source, published tables or the priority of the results independently. I did not repeat the coordinator's build or axiom audit. I read the three security test modules and did not rerun their full searches. I profiled only `Coron17/Simulation.lean` and `CGV14/Composition.lean`. I did not verify the order in which the author ran evaluations and wrote proofs.
