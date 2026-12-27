# Independent review of direction D

## Verdict

**Accept with corrections.** The 83 copied declarations match the source. The index gives the correct axiom sets for 228 distinct theorems. Both appendix blocks ran successfully. Several English statements change a quantifier or omit a necessary hypothesis. Lean accepted counterexamples to those readings. This commit changes no library declaration. I checked literature claims against local notes and relied on the coordinator for the build and audit. I did not run the slow suite.

## Findings

### Wrong

1. **The index reverses the scope of negation for Goubin's function.** `docs/paper/theorems.md:267` and `docs/paper/report.md:587` describe `not_isXorAffine_goubinPhi_left`. The index says “for each `r`”. `Masking/Gadgets/Goubin.lean:127` proves `¬ ∀ r, IsXorAffine (fun x => goubinPhi x r)`. The proof uses `r = -1`. Lean accepted the following for every width.

   ```lean
   example (k : ℕ) : IsXorAffine (fun x : BitVec k => goubinPhi x 0) := by
     simpa only [goubinPhi_zero_right] using (isXorLinear_id (k := k)).isXorAffine
   ```

   Write “For each `k ≥ 3`, some `r` makes `x ↦ goubinPhi x r` nonaffine.” Include the same qualification for the source comment in Section 13.

2. **The joint distribution claim omits the privacy threshold.** `docs/paper/theorems.md:176` and `docs/paper/report.md:729` describe `Simulatable.joint_sharing`. The theorem requires `hS : ∀ i, (S i).card ≤ t` in addition to `enc.IsPrivate t` and `Simulatable obs S` (`Masking/Security/Relations.lean:121`). Take one input, `boolEncoding 2`, `t = 1`, both shares selected and a constant observation. Lean proved privacy at order one, simulatability and unequal joint distributions for the two secrets. The XOR of the selected shares gives the secret. State the bound for each input. In the NI proof it follows from `(hS i).trans hP` at line 153.

3. **ISW wire tags alone do not imply SNI.** `docs/paper/theorems.md:325,326` omits essential premises of `ISW.coupling` and `ISW.sni_of_tags`. In `Masking/Gadgets/Mult.lean:551`, the inputs must agree on `P.image (demand P u)` for each input `u`. With two shares, one row tag and no outputs, all-zero and all-one inputs fail the row's equality test for every shift. Lean checked this at one bit.

   At lines 992 to 998 the theorem takes an allocation `f`, a wire equality under `Safe` and a separate output equation `ho`. Lean accepted the wire hypothesis for `xorGadget 2 1` with row tags and the empty allocation. Each share and XOR gate uses its own row. Yet `xorGadget_not_isSNI 2 1` rules out SNI at order one. State the input agreement in the coupling row. In the SNI row require both the wire equality and the equation that each output difference equals `xorSum (entryDiff x y q i)`. Add that `ISW.trace_body` supplies this equation in `report.md:816`.

4. **Emitting a gate does not determine the identifier a loop returns.** `docs/paper/theorems.md:123` describes `BuildM.mapM_ids`. I checked a two-step `mapM` over an empty Boolean program. Each step emitted `Bit.const true` and returned `0`. Lean computed two gates and the list `[0, 0]`. `Masking/Circuit/Execution.lean:37` requires both a size increase of one and a return value of `N + t.size` at each step. Write “A loop that emits one gate per element and returns each new gate's identifier produces consecutive identifiers.”

5. **Two negative results lose their parameters in prose.** `docs/paper/report.md:505,705` generalizes `refreshMasks_three_not_isSNI` and `goubinB2A_not_isNI`. The statements at lines 686 to 690 are correct. I evaluated SNI at order one for `refreshMasks 2 1` and NI at order one for `goubinB2A 0` and `goubinB2A 1`. All three decisions were true. Write “For three shares and `1 ≤ k`, the first update of the last share together with output share 0 refutes SNI at order two.” The output-only claim remains true. Write “For `2 ≤ k`, Goubin B2A has probing security and fails NI at order one.” The private `refreshMasks_not_isSNI_two` covers every `n + 2` at order two with `1 ≤ k` (`Masking/Gadgets/Linear.lean:719`).

6. **The BCZ gate inequality admits equality.** `docs/paper/report.md:956` states a strict comparison. `bczGates_le_bczOps` proves `≤` (`Masking/Gadgets/HighOrderB2A.lean:1041`). Lean proved equality at both 0 and 1. Write “`bczGates n ≤ bczOps n` for all `n`. The inequality is strict in the displayed rows, from 2 to 8.” Keep the wrapper's extra constant gate separate. At one share the wrapper has two gates and `bczOps 1 = 1`.

### Misleading

7. **The main simulator row drops `[Inhabited V]`.** `docs/paper/theorems.md:8,34` presents `simulatable_iff_exists_simulator` without the condition given at line 159 and in `Masking/Security/Simulatable.lean:144`. I checked `V = Ω = Empty`, one input with one share, `R = Unit` and `S () = ∅`. No full input exists, so `fun x _ => x () 0` is simulatable. The unique restricted input would require a function `Unit → Empty`. Lean proved that no such simulator exists. Add “For inhabited `V`” and say the simulator takes randomness of type `R`.

8. **The probability and permutation claims need conditions on the sample space.** `docs/paper/report.md:196,217,228,1070` mixes general gadgets with `MaskedCircuit.toGadget`. Lean accepted `SameDist` for constant true on `Unit` and `Bool`. Their sizes preclude a bijection. State that `SameDist.exists_equiv` uses a common finite domain (`Masking/Security/Simulatable.lean:92`). Interpret counts as probabilities only for nonempty spaces.

   A semantic `Gadget` allows arbitrary `R`. Lean proved `IsProbingSecure G (boolEncoding 2) t` for every `G : Gadget Unit Unit 2 2 Bool Empty Unit` and every `t`. Take `out _ _ := ()` and eliminate the empty random argument in `wire`. Both secrets have sharings. Empty randomness makes the counts zero, including in `IsUniform`. It also makes `Implements` vacuous. Restrict the claim at line 231 to circuits with inhabited values. The circuit translation fixes `R` to `Fin c.randCount → V` (`Masking/Security/Gadget.lean:42`, `Masking/Security/Notions.lean:49,59`, `Masking/Circuit/Masked.lean:86`).

9. **The builder does not certify the source of a wire.** `docs/paper/report.md:148,155,158,188` describes `freshRand`, `buildOk` and probe coverage. CSLib's `Wire inputCount j` admits any input and only earlier gates. Gate zero can read inputs. `freshRand base` increments a counter and returns `base + nextRand` (`Masking/Circuit/Builder.lean:104`). I checked that `buildOk 1 1 1 1 1` accepts a Boolean body returning `[[a]]` after `a ← freshRand 0`. Wire 0 is the share. Wire 1 is the random input. State the required base `m * nI`. List the checks on the flag, allocation count, output shape and wire resolution.

   `MaskedCircuit.WellFormed` requires resolved outputs. `Complete` requires a surjective `src` (`Masking/Circuit/Masked.lean:92,96,199`). Qualify full probe coverage by `Complete`, supplied by `complete_build`. In `theorems.md:254` require a well-formed, correct SNI circuit. The minimum in `report.md:963` ranges over such circuits without a completeness condition (`Masking/Complexity/LowerBound.lean:97,168`).

10. **The composition discussion combines distinct rules.** `docs/paper/report.md:54,411,741,1072` and `docs/paper/theorems.md:197` concern `Masking/Security/Composition.lean:109,128,134,166,239`. Describe NI, SNI and PINI as sufficient under their respective wiring and privacy hypotheses. Lean evaluated `xorGadget 2 1` as PINI at order three and insecure for probing at order two. Privacy matters.

    Limit `[Unique κ]` to the four sequential NI and SNI rules in Section 5.3. Parallel composition uses `prodCongr`. `IsNI.comp_refresh` has two middle inputs. It assumes SNI of `Rf` and proves NI. Lean accepted this rule at order one with `Gadget.wiring (Unit ⊕ Unit) 2 Bool` and an `Rf` that outputs two false bits. Lean also proved that this `Rf` fails `Implements` for the identity under `boolEncoding 2`. State functional correctness separately.

    `IsSNI.comp` uses `IsSNI.comp_isNI` and `h₁.isNI`. The proof that charges middle shares as output probes belongs to `IsNI.comp_isSNI_tight`. State its bound as at most `P₁.card` shares **of each input** when `P₁.card + P₂.card ≤ t`.

11. **The BCZ entries omit execution and induction hypotheses.** `docs/paper/theorems.md:357` to 360 and `docs/paper/report.md:841,865,927` describe four lemmas.

    * `BCZ.run_cm` requires `Valid s xs`, `xs.length = n + 1` and `base + s.nextRand + bczRand n ≤ N` (`Masking/Gadgets/HighOrderB2A.lean:770`). With zero available inputs and `xs = [0,0]`, Lean computed zero gates for `bczCM 0 1`, although `bczGates 1 = 1`. State the conditions and count added gates and consumed masks.
    * `BCZ.simulate` at line 1017 also requires a matching execution, `1 ≤ n`, internal probes in the allocated region, output probes among the returned wires and combined count at most `n`. Describe direct input probes separately under `secure_top`.
    * For `2 ≤ n`, `BCZ.couple` needs `p + o ≤ n`, `L.card + T.card + a + b + m ≤ p`, `u ≤ o + m`, `v ≤ o + m`, `u + v ≤ o + m + (n - 2)` and conditional child budgets (`Masking/Gadgets/BCZSimulation.lean:273`). It chooses one request, then a permutation for each matching pair of inputs.
    * `BCZ.simulation_step` at line 377 requires the partition bounds, mask layout, child port equations and `hmatch`. It returns `SimulationAux`. Explain the case split at line 407. Above budget it requests all inputs. Within budget it calls `couple`. At equality it may request the total XOR. Below the limit it requests at most `p` shares. This last case gives the stated SNI result.

12. **The evaluation section implies that theorems extend every decision to larger widths.** `docs/paper/report.md:447,1010,1011` includes `domAnd`, which takes no width parameter. `MaskingTest/Security.lean:55,56` checks SNI at order one and its failure at order two for `bczB2A 2 2`. `bczB2A_isSNI` proves only the positive result at order `n - 1` for `1 ≤ n` (`Masking/Gadgets/HighOrderB2A.lean:1285`). Identify each extension by theorem. Keep the negative BCZ decision, Goubin B2A's positive NI decision at one bit and A2B's negative NI decision at two bits specific to those instances. In `docs/directions/D.md:70` distinguish the positive order-one SNI checks for `refreshMasks` in `MaskingTest/Slow.lean:22,26`. The library has no corresponding named positive SNI theorem.

13. **The attribution of the cost functions exceeds the evidence.** `docs/paper/report.md:916,926,956` attributes four functions to the papers. Research note 02, lines 46, 66, 67, 212 and 213, labels the operation formulas, the random word convention and the BCZ randomness recurrence S. It labels the BCZ randomness closed form D. It leaves Coron's randomness count unconfirmed. Give those labels separately. Describe `coronRand_closed` as a proof about the library recurrence. A proof of that identity cannot establish its provenance. Label the adjusted per-level comparison D and restrict it to recursive steps with `n ≥ 2`.

14. **The comparison with earlier work loses qualifications.** `docs/paper/report.md:1016,1031,1032,1033,1037,1045,1047,1053` and `docs/directions/D.md:66` draw on several searches.

    * Give cslib-frontier's multiplication over a finite **commutative ring** and its refresh over a finite additive group. Note 01, lines 71 to 81, distinguishes these results. Preserve the scope of V for MPC file headers and FreeHold headers and statements. Note 01, lines 21 and 107 to 120, reports no builds of these developments. It reports the EasyCrypt result through Belaïd's thesis. The search did not find the scripts.
    * Say that HOME checked **probing security** at orders one to four (note 02, line 98). Attribute the CheckMasks range of two to five shares to note 01, lines 133 and 147. Note 02, lines 97 and 215, leaves the maximum unconfirmed.
    * Record both BCZ sources separately. Note 02, line 24, reports its own access limit. Note 03, lines 14 and 265 to 267, allows V through an author's thesis or chapter. These statements can coexist. Replace the assertion of disagreement at line 1053 and in the BCZ reference with the scope of each search.

### Weak

15. **Some requested statements and circuit details are missing.** `docs/paper/report.md:479,525,621,639,778,811` and `docs/directions/D.md:73` leave the following gaps.

    * Copy the four `addGadget` statements from `Masking/Gadgets/Linear.lean:278` to 295. Include the `*_buildOk` statements, `goubinB2A_xorNonlinearCount` and the explicit output equations `goubinB2A_output` and `goubinA2B_output` (`Masking/Gadgets/Goubin.lean:174,252,916`). Describe the index as a selection. Give a selection rule for the 165 omitted public theorems.
    * Show `goubinA2BLoopM`, `goubinA2BBody` and `goubinSNIBody` at lines 561, 575 and 957. The SNI circuit computes `Φ a₁ (r ⊕ a₂)`, combines it with `a₁`, then combines that result with `Φ a₁ r`. Intermediate wires matter. Complete the A2B proof account with the final XOR and `safe_output` in `bodyA2B_run` at lines 884 to 890.
    * In `Masking/Gadgets/Mult.lean:50,67`, the random word goes to entry `(i,j)` and the masked expression to `(j,i)`. Rows use XOR. Say that `ISW.run_pairs` proves `PairSpec`, which fixes the XOR of a pair of entries (lines 193 to 205). It does not fix each entry separately.

16. **Some index rows give topics in place of assumptions and conclusions.** Qualify the decidability statements in `docs/paper/report.md:64,216` by the finite enumerations and decidable equalities in `Masking/Security/Notions.lean:86` to 110. For example, deciding NI requires finite wire, value and input types. Put the section variables at `report.md:296` after `Implements`, which precedes them in the source.

    At `docs/paper/theorems.md:125` to 128, specify valid arguments for `Word.run_emit`. For `Word.run_mapM`, give the fixed costs, zero new random words, valid identifiers and mapped values. Specify a single output sharing for `Word.wire_val` and `Word.output_list`. The latter also takes a returned list of the prescribed length (`Masking/Circuit/Execution.lean:134,220,296,310`).

    At `theorems.md:88`, give the degree bound as `d + 1` before differentiation and `d` afterwards (`Masking/Foundations/XorAffine.lean:162`). At line 135, specify a single shift for each pair of secrets that works at every position. Swapping the secrets inverts it (`Masking/Security/Encoding.lean:86`). At line 144, state that output on `x` after `mapInputs f` equals the original output on `x ∘ f` with the same randomness.

    At `theorems.md:220` to 222, use the cardinality of a **set of distinct output wires**. `liveCount_last` equates counts. `width_mono` uses set inclusion (`Masking/Complexity/Measures.lean:218,236,265`). At `report.md:909`, describe `KIndependent` and `KLinear` as direct conditions on natural numbers (`Masking/Complexity/Asymptotics.lean:35` to 52). At lines 1023 and 1087, specify lower bounds on the minimum cost of a function. `two_pow_le_bczGates` already bounds one construction from below.

17. **Section 13 misses source comments that need qualification.** Extend `docs/paper/report.md:1093` with these entries.

    * `README.md:125` says an invalid reference clears `ok`. For a single input with no gates, Lean verified that `pure [[1]]` keeps `ok = true` and fails `buildOk`. Limit the flag claim to operations that check references. At `Masking/Circuit/Masked.lean:164` describe the random allocation counter.
    * Add the bounds from `Linear.lean:255,728` and `Mult.lean:1154` to the comments directly above those declarations. At `MaskingTest/Security.lean:39`, include width zero in the cases where Goubin B2A satisfies NI at order one.
    * `Linear.lean:590` describes uniform and independent outputs. The conclusion of `refreshMasks_outputs_simulatable` states independence from input shares. Attribute uniform sharing to the separate bijection `refreshEquiv` for positive share counts.
    * `HighOrderB2A.lean:126` says “smaller”. `bczOps_le_coronOps` states `≤` for `n ≥ 3`. State the weak inequality as proved. At line 1040 specify the inner program. At `Mult.lean:1033` describe the flag count and give the AND interpretation from the actual gate list.
    * `Masking/Complexity/Measures.lean:284,289` describes semantic nonlinearity. Use “operations without the corresponding flag”. For instance, `Masking/Circuit/Basis.lean:133,139` excludes complement from `IsAddAffine` and proves `not_eq_allOnes_sub`.
    * Research note 05, lines 20 to 22, also needs `1 ≤ k` for the stated A2B size formula and `1 ≤ n` for BCZ correctness and SNI.

18. **The appendix prints decisions without asserting them.** At `docs/paper/report.md:1218` to 1222 I got `false`, `false`, `false` and `10` in order. A change to any result would still let the file compile. Use `#guard !decide` on the three propositions and `#guard (goubinA2B 0).size == 10`. I ran all four guards successfully. Preserve the independent proof of `domAnd_fanout_not_isNI`.

### Cosmetic

19. **The name and copy conventions need a scope.** `docs/paper/report.md:15,16,1137` applies them to all names and blocks. Give the qualified forms `Gadget.obs`, `MaskedCircuit.toGadget` and `BCZ.Request`. Limit the copy claim to declaration excerpts in Sections 2 through 9. Appendix A defines `fan` and its lemmas at the root after `open Masking`.

20. **The file check misses the last section's layout.** `docs/directions/D.md:74,113` reports a program check. On rerunning `.scratch/CheckDocs.lean`, I saw 24 file comparisons with a blank expected path. `docs/paper/theorems.md:343` uses a sentence where the checker expects a file heading. I checked the paths manually. Only `BCZ.couple` and `BCZ.simulation_step` are in `BCZSimulation.lean` in that section. The other 22 are in `HighOrderB2A.lean`. Record the manual check or put an explicit file column on those rows.

## Checked and found correct

* **Coverage and trust.** I compared the 245 table rows, including 17 repeats, with the source. The 83 excerpts match after whitespace normalization. I reran the axiom queries and declaration counts. The 228 sets split into 210 PCQ, 5 PC, 4 PQ, 2 P and 7 empty. The separate counts of 841 audited declarations, 1,724 total and 393 public theorems with positions agree.
* **Definitions.** M denotes my comparison from memory. For nonempty sampling spaces the counting definitions express exact laws. The four notions use the usual fixed probes, perfect simulation, tight NI, per-input SNI and common PINI indices (M). Note 03, lines 304 to 309, supports these readings. D adds no library definition. Its appendix abbreviation `fan` uses `Gadget.mapInputs` to feed one sharing to both DOM inputs. Gate 1 computes `x₀ ∧ x₁`. The proof excludes each possible omitted share using `SameDist.exists_equiv`.
* **Instances.** At `n = 3, k = 2, t = 2`, the share-wise and refresh results, ISW and BCZ apply with nonempty inputs. Lean checked full refresh, NI for two sequential `refreshMasks` gadgets and the composed ISW then BCZ example at this order. It checked PINI composition with two middle sharings at order one via `Gadget.wiring`. All three Goubin circuits admit `k = 2, t = 1`. The five negatives have witnesses at two shares and two bits for XOR, ISW and B2A, three shares and two bits for refresh, and fixed bits for DOM. The table of separations follows by specializing the orders.
* **Boundaries.** With zero XOR or additive shares only zero decodes. With one share the advertised `n - 1` protection has order zero. BCZ excludes zero shares from correctness and SNI. At width zero the appendix proves SNI for any order by subsingleton values. Empty input indices give one secret tuple. Empty output indices make `Implements` vacuous and reduce SNI to NI. Large orders for share-wise NI and PINI do not ensure encoding privacy.
* **Proofs and evaluations.** The borrow induction, masked carry invariant, refresh coupling and BCZ sum argument follow the source. I reproduced the cost table for 2 through 8. `MaskingTest/Circuits.lean:68` to 78 samples inputs. Lines 82 to 90 exhaust small formulas. `MaskingTest/Security.lean:31,32,41,51,56` uses negative guards for DOM PINI and SNI, B2A NI, XOR SNI and BCZ SNI. `MaskingTest/Slow.lean:27,37` contains the negative refresh SNI and ISW PINI guards. The report marks that file unrun.
* **Hygiene.** The appendix proofs reuse the library. I found no new option changes or trust exceptions. The private helpers `exists_rand_of_simulatable` and `not_mem_or_of_card_le_one` recur in existing gadget files. D adds no copies. The limited priority wording in Section 11.1 fits the search notes.

## Improvements

1. **Make each main claim reproducible.** Pair the fully qualified name and source location with the statement including section assumptions. Put one admissible instance and the nearest failing boundary beside each conditional result. Use executable assertions for finite checks. Distinguish the formulas proved in Lean from their bibliographic sources.
2. **Work through one composition from SNI to probing security.** Extend the appendix's ISW and BCZ example with the encoding hypothesis. I checked this instance in Lean. It concerns the semantic composition and fixes the order, the two word inputs and the source of privacy.

   ```lean
   example : IsProbingSecure (((bczB2A 3 2).toGadget (wordInterp 2)).comp
       ((iswMul 3 2).toGadget (wordInterp 2))) (xorEncoding 3 2) 2 :=
     ((bczB2A_isSNI 3 2 (by decide)).comp (iswMul_isSNI 3 2)).isProbingSecure
       (xorEncoding_isPrivate 2 2)
   ```

3. **Compare individual results with the closest published or formal results.** Use the notes' labels at the point of comparison. These references locate the central claims.

   * For simulation, refresh and fan-out, cite Belaïd's thesis, Definition 11, Lemmas 2 and 4, and Section 4.3.1 (V). Lemma 4 assumes SNI of both gadgets and concludes SNI. Compare Barthe et al. 2015 on fixed orders with the 2016 SNI proofs (note 01, lines 119 and 120).
   * For NI, SNI, PINI and composition, cite Cassiers and Standaert 2020, Definitions 3 to 5 and Propositions 1 to 5, and their 2021 Definition 11 (V). Compare the two-input separations with the one-input, one-output implication in Goudarzi, Prest, Rivain and Vergnaud, Section 3.3 (V).
   * For formal precedents, name the DeepMind formalization of Zaccaria for XOR PINI and two-domain DOM failing PINI. Compare the DOM wires and leakage model with FreeHold's positive result. Include cslib-frontier's `fanoutWithRefresh_isTSNI` (note 01, lines 75, 89 and 113, V within scope).
   * For conversions, cite Pauls 2023 on Goubin B2A, Coron's CheckMasks, Gigerl, Primas and Mangard on Coco, and Gao et al. on HOME (notes 01 and 02). Compare the BCZ request cases with Lemma 7 and Theorem 2 as recorded in note 03. For costs, compare CGV14 and SPOG19 under their respective word models. Distinguish the restricted Boolean compression bounds of Belaïd et al. 2016 (note 04, V through Thillard's thesis) from the library's general minimum-cost definitions.

## What you did not examine

I used local sources only. I did not check the external papers, build the cited developments, repeat the literature search or establish priority. I did not verify gate-by-gate agreement with published algorithms. I relied on the coordinator for the build and audit executable. I did not run the full slow suite, profile every declaration or replay every helper proof. The long scratch runs in `docs/directions/D.md:122` are self-reported. I did not reproduce them.
