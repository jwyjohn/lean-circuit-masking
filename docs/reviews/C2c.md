## Verdict

Accept with corrections. Lean proves correctness and the stated costs for the modeled circuits. The refresh, multiplication and refreshed one-bit conversion satisfy SNI at order `n - 1` for every positive modulus. I proved in Lean that share-wise addition cannot satisfy positive-order SNI for `n ≥ 1` and `q ≥ 2`. The full conversion meets the task's correctness and cost requirements. The commit leaves its general SNI proof open. I could check the paper comparison only against local sources.

## Findings

### Wrong

1. **The negative SNI comment covers too many moduli.** `MaskingTest/Gadgets/ModQ/Security.lean:53` describes `b2aBit` on arbitrary residue inputs. The library decision procedure accepted the following checks in my scratch file.

   ```lean
   #guard decide (IsSNI ((b2aBit 2 2).toGadget (modInterp 2)) 1)
   #guard decide (IsSNI ((b2aBit 2 4).toGadget (modInterp 4)) 1)
   #guard !decide (IsSNI ((b2aBit 2 3).toGadget (modInterp 3)) 1)
   ```

   Modulo 4 the domain includes nonbits. At two shares the coefficient `1 - 2*x` of the mask, up to sign, is always a unit modulo 4. Each output alone is uniform. The internal probes have the NI bound. Limit the negative comment to the tested triples `(n,q,t) = (2,3,1), (2,5,1), (3,3,2)`. Keep a positive full-domain check modulo 4. At line 65 qualify the maximal order claim with `q ≥ 2` and `n ≥ 1`. Lean accepts order 2 for `secB2ABit 2 1`.

### Misleading

2. **The report blurs the scope of the one-bit proof.** The discussion of `SecB2A_q` in `docs/directions/C2c.md` lines 132 to 133 claims security for each nonzero modulus. Lines 165 to 166 give the correct limit. `Masking/Gadgets/ModQ/B2ABit.lean` lines 573 to 592 prove `secB2ABit_isSNI` and `secB2ABit_probing_bits`. `B2A.lean` lines 213 to 242 prove `secB2A_implements` and `secB2A_bits`.

   Replace the sentence with “For every positive width we prove correctness in `ZMod q` for every `q`. For one bit we prove SNI and probing security for `q ≠ 0`. For multiple bits we evaluate SNI at order 1 in three cases.” Only `(n,k,q) = (2,2,3)` uses all residues. The cases `(2,2,5)` and `(2,3,3)` use bits.

3. **The matrix theorem requires a fixed choice for each input.** `Masking/Gadgets/ModQ/MaskedMatrix.lean:24` to `29`, `126` to `131`, `369` and `docs/directions/C2c.md:66` describe `Local` and `gadget_isSNI`. The function `row : ι → Bool` cannot depend on `i,j`. I proved in Lean that no such function exists for `m x i j = x 0 (min i j)` with one input, two shares and `V = ZMod 3`. Each entry reads one of the two listed indices. Both off-diagonal entries read index zero. Replace the reference to `side` and the informal condition with “For each input `u`, fix either the row index or the column index for all entries. Agreement on these selected shares implies agreement on the entry.” The diagonal and product instances satisfy this condition.

4. **The order of NI adds no strength above `n - 1`.** `docs/directions/C2c.md` lines 82 and 160 to 161 and `Masking/Gadgets/ModQ/Conversion.lean` lines 35 to 37 discuss `b2aBit_isNI` and `B2ABit.sem_isNI`. I checked this implication in Lean for any gadget with `n` shares per input.

   ```lean
   example {ι κ V R W : Type*} {n o : ℕ} [Fintype R] [DecidableEq V]
       (G : Gadget ι κ n o V R W) (h : IsNI G (n - 1)) (t : ℕ) : IsNI G t := by
     intro P _
     by_cases hP : P.card ≤ n - 1
     · exact h P hP
     · exact ⟨fun _ => Finset.univ, fun _ => by simp; omega, simulatable_univ _⟩
   ```

   For `P.card ≥ n`, the simulator can use all shares of each input. Smaller sets already fall under the premise. Credit the extension to arbitrary residues when `q > 2`. Describe the order as an equivalent formulation. The extra probe sets in `Security.lean` lines 51 to 52 impose no further restriction.

5. **Several module comments omit hypotheses.** `Masking/Gadgets/ModQ/MaskedMatrix.lean:24` and `Conversion.lean:21` to `22` include infinite groups or rings in their security claims. `gadget_isSNI` and `sem_isNI` require `[Fintype V]` and decidable equality. Keep the unrestricted language for `sum_entry` and `sem_implements`. State finiteness for security. Also give `q ≠ 0` for the security statements in `Linear.lean:16` to `19` and `Mult.lean:15` to `17`. In `B2ABit.lean:13` to `28` require at least one share for the probing statement and the closed cost identities. At zero shares the size is zero and the identity in `secB2ABit_size` would read `6 = 0`.

6. **The privacy warning needs a domain and an order.** `Masking/Gadgets/ModQ/B2AProgram.lean:38` to `43` and `docs/directions/C2c.md:50` to `55` discuss `bitEncoding`. Lean's `decide` found `(bitEncoding 2 (ZMod q)).IsPrivate 1` true for `q = 1, 2, 4` and false for `q = 3`. Use “For odd `q ≥ 3` and `n ≥ 1`, one share equal to the inverse of 2 forces that decoded secret. Thus the full ring encoding fails privacy at order 1.” Such a tuple exists, and a sharing of zero cannot contain this value. At `q = 1`, `ringBit true = ringBit false`. At `q = 2` bits exhaust the ring. Reserve “embedding” for a ring with distinct zero and one.

7. **The exhaustive correctness tests range over bits.** `docs/directions/C2c.md:110` and the heading in `MaskingTest/Gadgets/ModQ/Circuits.lean:79` say “all inputs”. `Checker.lean:108` to `114`, `correctB2A`, visits `2^(m*n)` share tuples. For `secB2ABit 2 3` it checks four tuples and nine random vectors per tuple. The full ring has nine input tuples. Use “all Boolean input tuples and all residue masks” in both places. The `Implements` proofs cover the full ring.

8. **A count of residues does not specify a bit sampler.** `docs/directions/C2c.md:131` and `Masking/Gadgets/ModQ/B2A.lean:258`, `secB2A_randCount`. Lean counts `k*n*(n-1)` random inputs in `ZMod q`. For instance, `ZMod 4` has characteristic 4 and the field of four elements has characteristic 2. Also, a fixed number of fair bits cannot sample three residues exactly uniformly. Use `ZMod q` for the general result. Restrict field notation here to prime moduli. Attribute the bit count to the paper's cost convention. The Lean model assumes independent uniform residues for security.

### Weak

9. **Item 1 needs an explicit negative result for addition.** `Masking/Gadgets/ModQ/Linear.lean` lines 123 to 135 prove `modAdd_isPINI` and `modAdd_isNI`. `docs/directions/C2c.md` lines 71 and 112 list these results and one negative evaluation. Add the exception to the open points and state `modAdd_not_isSNI` for `1 ≤ n`, `2 ≤ q` and `1 ≤ t`.

   My scratch proof used `IsSNI.simulatable_outputs` with the singleton output `(0,0)`. Its input budget is zero. By `(ModQ.modAdd_refines hn).out`, this output equals `x 0 0 + x 1 0`. Compare all-zero inputs with inputs where every share of the first summand is one and the second stays zero. The deterministic observations are zero and one. The same argument underlies `xorGadget_not_isSNI` in `Masking/Gadgets/Linear.lean:255`.

10. **The checker relies on input conventions.** See `check`, `holds` and `correctB2A` in `MaskingTest/Gadgets/ModQ/Checker.lean` lines 58 to 114 and 133 to 135, and `Security.lean` lines 13 to 19. The checker concatenates digits in the standard layout. It never consults `c.src`. When `m*nI > 0`, `dom = 0` makes the input enumeration empty. Lean evaluated `holds (modAdd 2 2) true 1 (dom := 0)` to true and the default call to false. The default call for `modAdd 2 0` also passed vacuously.

    Require the standard layout and `1 ≤ dom ≤ q`. Require `q ≥ 2` for two distinct bit values. Check the output layout separately. In scratch, `correctB2A (secB2A 2 0 3)` returned true while `buildOk` returned false. The body returns `[]` and `outSum` drops missing wires. The committed cases satisfy these preconditions.

11. **Two generic comments need their premises.** In `Masking/Gadgets/ModQ/Assembly.lean` lines 29 and 201 to 207, `refines_of_run` also requires a semantic zero wire and matching outputs under the same random bijection. Coverage alone allows permuted outputs. Add both conditions.

    In `Transfer.lean` lines 109 to 121 and `docs/directions/C2c.md:68`, describe `IsNI.sameDist_embedded` as a `SameDist` statement for any share map. Require nonempty random and sharing spaces for its probability interpretation. By `Masking/Foundations/Count.lean` lines 53 to 54, an empty sample space makes both products zero. Lean accepts `(boolEncoding 0).IsPrivate 1` even though true has no such sharing. The concrete probing proof uses positive share counts.

12. **Specify the value and cost models.** In `Masking/Gadgets/ModQ/B2A.lean` lines 18 to 22 and 210 to 242, state `k ≥ 1` for `secB2A_implements` and `secB2A_bits`. Each `b u` is a tuple. Its XOR gives one bit. The equality lives in `ZMod q`. At `k = 2, q = 3`, two decoded ones give zero. In `docs/directions/C2c.md` lines 155 to 157, distinguish `x < q` for a particular word from `2^k ≤ q` for all words. Both bounds concern positive `q`. At `q = 0` the ring is the integers.

    At line 179 exempt `secB2A_randCount` from the positive width requirement. In lines 84 and 89 to 92 label the polynomial identities as proved and the table comparisons as evaluations against transcribed constants. The `2*k*n` extraction charge in `secB2A_ops` at `B2A.lean:281` is an external cost assumption. The circuit accepts separate bit sharings.

13. **The report omits close prior results.** The disclaimer of priority in `docs/directions/C2c.md` lines 192 to 203 is appropriate. Add comparisons for `modAdd_isPINI`, `modRefresh_isSNI`, `modMul_isSNI` and the conversion theorems. M marks comparisons from memory.

    * `docs/research/01-formal-verification-of-masking.md` lines 69 to 76 report Lean proofs in `cslib-frontier` of `maskedAdd_isTPINI`, `iswRefresh_isTSNI` for finite additive groups and `iswMul_isTSNI` for finite commutative rings. Compare its distributions on traces with the explicit circuit refinement and gate counts here. Line 120 also cites the EasyCrypt refresh and multiplication proofs via Belaïd's thesis.
    * M. Retain Ishai, Sahai and Wagner (2003) for the probing model and pair masks. Compare Rivain and Prouff (2010) for field multiplication. Cite Barthe et al. (2015, 2016) for NI and SNI. The library uses tight NI with the actual probe count. SNI charges only internal probes to the input budget. Cite Cassiers and Standaert (2020, Proposition 4) for PINI of share-wise linear functions. Here `addSem` uses the same share index on both inputs.
    * `docs/research/02-conversion-algorithms.md` lines 68 to 77, 98 and 169 to 173 support the bitwise SPOG19 attribution and formula. Distinguish row 17 from the adder method in row 16. Compare Gao et al.'s HOME checks at fixed probing orders, the quadratic one-bit table method of Coron, Gérard, Montoya and Zeitoun (2022), and the arbitrary-modulus conversion of Coron et al. (2023, 2024). HOME checks probing security. The note gives no HOME proof of SNI.

### Cosmetic

14. **Describe the wire classifications as proof aids.** See `Wire.ReadsMask` and `Wire.idx` in `Masking/Gadgets/ModQ/Conversion.lean` lines 26 to 33 and 167 to 180. The mask branch includes an individual random wire and functions of the final mask sum. A direct input probe needs only the new input. `.out 0 0` passes `ReadsMask` but has value `x 0`. `idx (.share i)` returns zero. Document the positive-stage case split and the placeholder index for wires that need no earlier share.

15. **Reuse identical helpers and qualify timing claims.** `MaskingTest/Gadgets/ModQ/Checker.lean:117` duplicates `MaskingTest.lcg` in `MaskingTest/Util.lean:16`. Import the utility and use its generator. Factor the common `pairEquiv` witness in `Linear.lean:390` to `392` and `Mult.lean:328` to `330`. Likewise share the `.rand` witness in `B2ABit.lean:448` to `456` and `539` to `545`. Replace “two shares only” in `Security.lean:13` to `14` with “very small circuits”. The library decision procedure also accepted order 1 for `modRefresh 3 2` in scratch.

## Checked and found correct

* In `Execution.lean` and `Assembly.lean`, `Has` proves wire validity and value. `Step` tracks gate counts, mask use and `Covered`. With `Carried`, these lemmas yield `Gadget.Refines`. A single random bijection works for all wires. The transfer lemmas preserve `Implements`, NI, SNI and PINI. The concrete proofs cover inputs, masks and intermediate gates.
* `MaskedMatrix.entry` cancels masks in pairs. `acc` covers every partial row sum. `sum_entry` gives the additive sum for `diag` and the product of sums for `prods`. `modMul` follows the order of `iswPairsM` and `iswMulM`. The old XOR coupling is specific to words. The new signed coupling applies to both gadgets.
* `ringXor_bits` and `bitEncoding_bits` connect the ring fold to `boolEncoding`. `sum_shareOf` gives the invariant of `convM`. `Causal` and `shiftStage` support the permutation in `simulate`. `bitEquiv` splits the conversion and refresh masks bijectively. `secSem_isSNI` uses `IsSNI.comp_isNI` through `Fin 1`. For three shares modulo 5, each Boolean secret has four Boolean sharings. `secB2ABit_probing_bits` compares their observations on up to two wires with six independent masks.
* `sum_bitOut`, `sum_hornerVal` and `foldl_horner` justify the weights in `secB2A_bits`. Bit zero has weight one. The circuit adds two gates per share for each bit after the first. `ModOp.IsAddAffine` excludes exactly `.mul`. The counts include each doubling as an addition.
* All main hypotheses have concrete instances at `n = 3, q = 5, k = 2, t = 2`. I checked 21 gates and three masks for multiplication, 27 gates and six masks for one bit, and 60 gates, ten multiplications and twelve masks for two bits. The last count gives `60 + 12 + 12 = 84 = T(3,2)`. At zero shares only zero decodes. At zero or one share the claimed SNI order is zero. Empty input families make input agreement automatic. The concrete positive-width gadgets use inhabited input and output index types.
* Both test modules passed. The build ranges, cost arrays, trial counts and listed security cases agree with the guards. `Security.lean:31,33` uses `!decide`. Lines 37, 39, 54, 55 and 66 use `!holds`. The checker matches all four library checks. Moving output wires from internal probes to output probes preserves observations and tightens the budget. Omitting the constant `none` wire is harmless. Comparing each histogram with its zero-filled representative tests agreement on the chosen shares.
* I profiled all ten library modules and all three test modules individually with one Lean thread. No library declaration stood out. The circuit and security tests took about 6 and 20 seconds respectively. One security evaluation took 8.6 seconds. I found no `set_option` overrides or naming violations. `MaskingTest.lean` omits these tests as disclosed.

## Improvements

1. Prove `secB2A_isSNI` for every positive width. For each bit, charge each observed Horner wire or final output to its share index in that bit's conversion. Apply one-bit SNI separately with independent masks. Cover the intermediate doubling gates as well. `ModQ.run_secB2A` currently assumes `∀ f, Φ f`. Replace that premise with coverage of the specific bit and Horner wires. Then apply `IsNI.sameDist_embedded`.
2. Connect `xorEncoding n k` to the separate bit sharings. Prove that taking bit columns preserves decoding and gives a bijection of the uniform sharing spaces. State the resulting word theorem using the unsigned integer value modulo `q`. Account explicitly for extraction operations and their probes.
3. Formalize SNI restricted to Boolean inputs for the unrefreshed `b2aBit`. Start the proof with the two-share identity above. For higher orders, a useful induction target is uniformity of the new additive sharing conditional on the previous stage. For bits the multiplier `1 - 2*x` is always a unit. Handle joint internal and output probes separately. This would settle the scope of the observations in `docs/directions/C2c.md:150` to `154`.

## What you did not examine

I reviewed commit `d7c53ae` offline. The PKC 2019 PDF was absent from the worktree. I could not independently check the algorithm listings, proposition wording, page 547 example, table transcription or hand comparisons. I did not verify the external developments or search for priority. I did not prove the custom checker's equivalence to the library. I relied on the coordinator's axiom and declaration audits.
