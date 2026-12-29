# Independent review of conversions modulo q

## Verdict

**Accept with corrections.** The balanced A2B, the word circuit existence criterion, the residue gadget and both round trips satisfy their Lean specifications. All 56 measured costs agree. One test description overcounts distinct tapes. Several statements in the text need the precise width, sampling or decoder conditions. The review proofs give the exact width criteria for the balanced circuit and remove the modulus bound from the full SNI divisibility result at positive width.

## Goal

Review the second pass of `docs/directions/P5.md` at `e47902f`. Library filenames below are relative to `Masking/Explore/PINIModQ/`. The original tests are in `MaskingTest/Explore/PINIModQ/`. The four review modules are in `MaskingTest/Review/P5b/`. Write M = 2^k for the number of possible word values.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed replacement text |
| --- | --- | --- | --- |
| Wrong | `P5.md` 462, `Reverse.lean` 14 to 29, `wordTest` | Three seeds give 1, 1, 3 and 3 distinct tapes. The first two circuits have zero random ports by `b2aQ_cost` and `recB2ARand`. The review test `Laws.lean` counts the tapes. | “All Boolean inputs on the unique empty tape for (0,2,2) and (1,3,4), and on three distinct tapes for (2,3,4) and (3,2,2).” |
| Misleading | `P5.md` 367 to 369, `dvd_twice_card_of_isNI_b2aQ` | The theorem needs two distinct word values and correctness. At k = 0, `recB2A n 0` is complete, well formed and satisfies weak correctness and every PINI order for any q. See `Laws.lean`. | “For q = 3329 or 8380417, k ≥ 1 and at least two shares, no circuit satisfying CorrectB2AQ with a fixed number of independent uniform k-bit words has perfect order-one NI. This excludes PINI at every positive order. Variable-length rejection sampling and approximate simulation lie outside the statement.” |
| Misleading | `TreeMerge.lean` 26, `Represents.append` | Canonical child values alone do not justify this sign test. At k = 3 and q = 5, two zeros give 3. The original test `Factors.lean` checks the sign test in the kernel. | “For 0 < q and 2*q ≤ 2^k, one sign test reduces the sum of two canonical child residues.” |
| Misleading | `B2AProgram.lean` 52 to 54, `residueB2A`, and `ResidueTape.lean` 23, `residueB2A_output` | A modular probe reports `BitVec.ofNat k a.val`. At k = 2 and q = 5 the values 4 and 0 agree as words. The earlier review test `P5/Sampling.lean` proves this. | “Each residue wire returns the low k bits of its representative. For 0 < q ≤ 2^k this is the full representative. For q > 0 the tape supplies independent uniform residues.” |
| Misleading | `OutputLaw.lean` 91 to 96 and 116 to 119, `CorrectB2AQ.uniform_residues`, `Converts.uniform`, and `P5.md` 340 to 341 and 385 to 388 | The general theorems assume `Fintype R`. `SameDist` uses cross multiplication. The empty tape **space** satisfies it even against a uniform Boolean law, as checked in `Laws.lean`. | “The theorems give SameDist count identities. On a nonempty tape space these give the stated uniform probability laws. Both concrete tape spaces are nonempty for q > 0.” |
| Misleading | `RoundTrips.lean` 13 to 15, `RoundTrips.arithmetic` | The field preserves the decoded residue. At (n,k,q) = (2,3,4), the tree on (0,0) with the zero tape followed by `b2aQ` with the all-one tape yields (1,3). The natural sum changes. See the guard in `Laws.lean`. | “The arithmetic round trip preserves the sum modulo q on canonical input shares and returns canonical words.” |
| Weak | `TreeCost.lean` 33 to 35, `treeWords_eq` | The comment gives the reduction cost. The theorem counts both expansions and the whole merge. | “Two refreshes, the first prefix sum and the reduction use 2, 3R − 1 and 3R + 1 blocks of n(n−1)/2 words, respectively, for R = ksRounds k.” |
| Cosmetic | `B2AProgram.lean` 16, `B2A.lean` 14, 35, 66, 124, `Counting.lean` 97 and `RecA2B.lean` 138, divisibility comments | “Word count” also denotes `randCount` in cost discussions. Divisibility here concerns the alphabet size. | Replace “the word count” with “the number 2^k of possible word values” in those comments. |

### Checked and found correct

* The builders give valid outputs and complete port layouts. The functional, SNI, PINI and probing statements use the indicated real circuits or the specified residue gadget.
* The finite counting proofs, the three alternatives in the existence theorem and the independent tape compositions match their statements.
* The exact costs, growth bounds, six limits, comparison boundaries and the coordinator's reported observations agree with the review evidence.

### Balanced conversion and the width boundary

`Block` requires `WellFormed`, `Complete`, a value predicate at every input and tape, and SNI at the child order. Only the value implication in `Represents` uses range conditions. `Block.expand` appends known zeros, refreshes, and removes requests for padding. `Rec.Strong` covers regional probes P and output indices O with `P.card + O.card < n`. Each child handles its own requests from `combine_transfer`. `Block.node` supplies the local zero. The standalone proof includes input probes and this zero. Both children have smaller positive sizes at every split. At zero and one shares the program passes through its ports.

The following results are kernel proofs in the review. `Tree.lean` proves `recA2BQ_raw` without a range hypothesis. On an empty list the result is zero. A singleton gives its word. Each larger list splits after half its length rounded down. Add the two child words modulo M, subtract q modulo M, and keep the original sum if the difference has its high bit set. This describes every tape even for noncanonical inputs. For example, at k = 3 and q = 3, a singleton 4 gives 4 and the pair (0,6) gives 3. The review guards check both. At q = 0 the subtraction changes nothing and no positive length input is canonical.

For q > 0, `Width.lean` proves two equivalences over **all canonical inputs, tapes and output indices**.

| Review theorem | Identity on the circuit | Necessary and sufficient condition |
| --- | --- | --- |
| `recA2BQ_width_iff` | Output XOR as a natural number equals the natural sum modulo q | `n ≤ 1 ∨ k = 0 ∨ 2*q ≤ M ∨ q = M` |
| `recA2BQ_decode_iff` | The two word decoders agree | `n ≤ 1 ∨ 2*q ≤ M ∨ M ∣ q` |

For the word criterion assume n ≥ 2, 2q > M and r = q mod M is positive. Then k ≥ 1. Set H = M/2. Use zero for every share except the last. For r ≤ H the last words 0 and r are both canonical and the sign test yields zero in each case. For r > H use r − H − 1 and H − 1. Both yield H − 1. The two last leaves are siblings for every n ≥ 2. Thus the root agrees while the required values differ. If M divides q every reduction keeps the word sum. The natural identity also needs room for the remainder. For k > 0 and q > M, the two words M − 1 and 1 with all other words zero require the unrepresentable value M. For example at k = 3 and q = 16 the word decoders agree even on (7,1), whose natural remainder is 8.

At n = 0 only the empty sharing occurs. At n = 1 the privacy order is zero. At k = 0 all words coincide. At k = 1 the only positive q with 2q ≤ M is 1, and q = 2 also works by the full alphabet case. At q = 1 the sole canonical input is the zero tuple. SNI at n − 1 and PINI at every t hold on all words for every q. At t = 0 the observation is empty. Above the full order the PINI budget can cover every input index when the request reaches n. This gives no higher probing order.

For n + 1 shares, `recA2BQ_isProbingSecure` samples canonical tuples in the fibre of each residue and an independent word tape. The order is n. The proof uses the additive sharing equivalence for 0 < q ≤ M. For n + 2 shares, `recA2BQ_probing_iff` samples all word tuples in the specified decoder fibre at order n + 1. Completeness exposes the inputs, so this experiment requires privacy of the encoding. The converse uses SNI. The fit premise matters. At two shares, k = 2 and q = 7, every sum is below 7. The word decoder equals ordinary word addition and the experiment is private although 7 does not divide 4. The review test `Laws.lean` proves this using `P5.wide_modulus`. Both privacy proofs work without 2q ≤ M.

### Reverse conversion and the counting hypotheses

`CorrectB2AQ` requires a ring sum equal to the input XOR for every tape when that XOR is below q. The output words can be arbitrary representatives. `Converts` requires the equality on all inputs and bounds each output word. It gives the natural remainder identity for all inputs and recovers the original word when the secret is below q. Output index 0 suffices since the type is `Fin 1`.

`exists_pini_b2aQ_iff` uses n + 2 shares and t ≥ 1. `exists_pini_b2aQ_all_iff` covers every n and t. Both assume 0 < q ≤ M. The class consists of unary word circuits with n shares at each end, a fixed number of independent uniform word ports and perfect simulation. `WellFormed` excludes missing outputs. `Complete` is surjectivity of the source map. It permits repeated sources and does not require a path from every port to an output. The necessity proof uses neither layout property.

* For q ∣ M, `b2aQ` follows `recB2A` by a constant and an AND per share. The mask q − 1 takes the remainder and the reduction preserves sums in `ZMod q`. The cost is `recB2AGates n k + 2*n` gates and `recB2ARand n k` words. It gives `Converts`. SNI at n − 1 and all-order PINI are independent of q. Probing privacy uses uniform XOR sharings at one fewer probe than shares.
* For zero shares, `recB2A 0 k` has empty input and output tuples. For positive n, `plainB2AQ (n−1) k` returns the XOR and zeros. It uses one constant and n − 1 XOR gates with no random port. It witnesses t = 0 and also every t when n = 1. Each branch has a concrete layout. The general existence predicate only asks for weak correctness.
* At q = 1 the weak equation is automatic. The mask produces all zeros. At k = 0 only q = 1 fits. Allowing q = 0 would make weak correctness vacuous for all inputs.

`dvd_twice_card_of_isNI_b2aQ` uses just four Boolean inputs with two varying coordinates. For each output, one-probe NI chooses at most one input coordinate. Equality of the two corresponding pairs of laws gives a rectangle identity for the sum over tapes in `ZMod q`. Adding over output coordinates gives q ∣ 2·card R. Correctness on those four inputs and these singleton simulations suffice. For `dvd_of_probing_b2aQ` only the singleton marginals at secrets 0 and 1 must coincide. Each secret has M^n Boolean sharings on n + 1 shares. Summing gives q ∣ M^n·card R. With one share and a nonempty tape, correctness at both secrets already gives distinct deterministic output residues.

Both arguments use k ≥ 1 and q > 1 to represent the two secrets. At q = 1 divisibility is trivial. An empty tape space gives zero on the right. A single share can satisfy NI by direct wiring. At t = 0 the plain circuit works even for q = 3 and k = 2. No uniform output or canonical output hypothesis occurs in either proof. A fixed tape of w words gives card R = 2^(k·w). Thus any odd factor greater than one is excluded at positive width. The fit bound in the two word corollaries converts divisibility by some power of two to q ∣ M.

`law_on_ring` chooses a Boolean input for each residue, retaining the specified input for its own residue. It uses only simulation of output projections and the corresponding sum identities. `OutputsSimulatable.hasUniformOutput` gives the joint residue law. With weak correctness the specified XOR must be below q. With `Converts` every input works and `canonicalEquiv` recovers the canonical word tuple. For n + 1 shares the fibre has q^n elements. This yields `dvd_pow_card_of_isSNI_b2aQ`. The proof works for n = 0, with divisor one.

The review test `Laws.lean` proves two stronger statements in the kernel.

* `fit_of_outputs` assumes positive width, at least two shares, weak correctness, a nonempty finite tape and simulation of all proper output projections. Then q ≤ M. Otherwise take a tape maximizing the first output word at secret 0. Match all other outputs at secret 1. The first output must increase by one, since its old value plus one is less than q. Match this first output back at secret 0 to contradict maximality.
* `full_order_dvd` gives q^n ∣ card R for n + 1 shares, q > 0, k > 0, weak correctness and order-n SNI. The empty space and one-share cases are immediate. In all other cases the preceding argument supplies the fit bound. Positive width matters for the extension. At k = 0 the word tape has one outcome and all words are zero.

### Randomness and round trips

`residue_sampler_iff` is exact for every k,w,m and q > 0. Equal preimage counts require q^m ∣ 2^(k·w). Conversely a finite equivalence splits off the residue vector and a complementary index. The theorem concerns arbitrary functions. It gives no gate bound. For m = 0 or q = 1 the target has one element. For k·w = 0 the source has one element. `residueTape_iff` sets m = k·n·(n−1). `dvd_of_uniform_readout` needs only one uniform readout at one input. `dvd_of_hasUniformOutput` uses a specified nonempty fibre. The canonical version uses q ≤ M and n + 1 shares to compute its size.

`residueB2A` is a gadget. Its tape type is `Fin (secB2A n k q).randCount → ZMod q`. Its wire type includes each input share, each shifted word and each extracted bit. It also includes every input, random port and gate of the modular `secB2A` circuit, plus its constant `none` probe. SNI uses the same probe positions as `secB2AWord`, with a fixed map on observations. For fitting q each residue observation retains its full value. The theorem includes all modular wires, with no circuit for generating the residue tape. `secB2A_size` counts modular gates only.

For k ≥ 1 and q > 0 the gadget has SNI at n − 1 and PINI at every order. Probing uses uniform Boolean inputs at order n on n + 1 shares. Correctness also assumes q ≤ M. At positive share count both constructions have the canonical law on their stated domains. `b2aQ_sameDist_residueB2A` compares the entire output tuple for each fixed input at k ≥ 1 and q ∣ M. It makes no assertion about equality of internal wire laws or about a sampler between tape spaces.

`RoundTrips` is a predicate on two gadgets. Its fields give the XOR identity for secrets below q, the residue decoder identity and canonical outputs for canonical inputs, SNI at n − 1, PINI for every t, and probing privacy for n > 0 at n − 1. The Boolean experiment uses uniform XOR sharings. The arithmetic experiment uses uniform canonical sharings. `canonicalProbing_iff` is definitional. The predicate itself does not specify a factorization of either gadget.

`residue_roundTrips` supplies both forward programs under 0 < q and 2q ≤ M. The compositions use product tapes. `Forward.word_roundTrips` takes any `Forward q c` and q ∣ M. Each `seqCircuit` splits one uniform tape into independent blocks and has valid outputs and complete ports. The generic theorem has no 2q ≤ M premise. The two library instances of `Forward` use that inequality. For the tree, the review decoder theorem supplies its value field also at q = M.

### Costs and limits

Write R = `ksRounds k`, e = R − 1 and p(i) = i(i−1)/2. Natural subtraction truncates at zero. R is at least one, including k = 0 and 1. Each internal node of size i pays 18i² + i + 2 + 2e(7i² − 2i) gates and (6R + 2)p(i) words. Leaves pay zero. The charges include both child expansions, the local zero, the first addition and the reduction. `recA2BQ_cost` relates the circuit to these sums. The two split statements require n ≥ 2.

Let S be `byLevel` at n. At depth j the split gives 2^j blocks of sizes ⌊n/2^j⌋ and ⌊n/2^j⌋ + 1. Exactly n mod 2^j have the larger size. `charge` omits blocks smaller than two. Write X = S(i ↦ i²), Y = S(i ↦ i). At n = 2^m these equal 2n(n−1) and mn. The gate and word totals become (18 + 14e)X + 2(n−1) + Y − 4eY and (3R + 1)(X − Y). At m = 0 both vanish.

`recA2BQ_bounds` gives upper bounds 38Rn² and 8Rn² for all n. For n ≥ 2 twice either cost is at least Rn². This proves both growth rates with the stated fixed parameters. At n = 0 or 1 the fold pays one gate and the tree pays none. The counts tie at two shares. The strict comparisons give n ≠ 2 for gates and n ≥ 3 for words.

The additions in `addQ_difference` cost 10n² + 2n + 2 + e(7n² − 2n) gates and (3R + 1)p(n) words beyond `compactAdd`. For conversion the extra pair of charges at size i is (10i² + 2i + e(5i² − i), (3R + 1)p(i)). The fold pays this at n for n − 1 steps. The tree sums it with S. Its tape length is exactly twice the reference length. These identities include zero shares.

`CostFactor` is convergence of the real quotient at `atTop`. In each row q and the parameter outside the limit stay fixed. The entries give the gate ratio and the random word ratio, in that order.

| Circuit over reference | n tends to infinity | k tends to infinity at n ≥ 2 |
| --- | --- | --- |
| `addQ` over `compactAdd` | k ≥ 2, (14R + 3)/(7R), (6R + 1)/(3R) | 2, 2 |
| `a2bQ` over `ksCgvA2B` | all k, (14R + 2)/(9R − 3), 6R/(3R − 1) | (14n² − 4n)/(9n² − 3n), 2 |
| `recA2BQ` over `recA2B` | all k, (14R + 4)/(9R − 1), 2 | (14X − 4Y)/(9X − 3Y), 2 |

The tree counts have leading coefficients 14R + 4 and 9R − 1 on X. The proof of Y/X → 0 sums (ui − 1)² ≥ 0 and uses X ≥ n² for n ≥ 2. This works for arbitrary n. The addition gate ratio tends to infinity for fixed k ≤ 1 as n grows and for n = 1 as k grows. Its reference tape is empty in both cases. At n = 0 the reference adder has size zero. For n ≤ 1 the folds each cost one gate, the trees cost zero and the four tapes are empty. Lean sets real division by zero to zero. Such a quotient gives no relative cost interpretation. The six limit statements use eventually positive denominators.

### Test coverage and proof hygiene

* The original `Tree` guards cover the four exhaustive cases, the four sampled cases and the stated comparison grid. The two printed tables use `#eval`. The new `Costs` guards compare the actual `size` and `randCount` of both builders against all 14 rows, including n = 5, 6 and 7 at each modulus. They also test the two choices of last word on real circuits for n = 2 through 7.
* `Counting` checks the counts [3,3,2] for reduction modulo 3, the two head counts [3,2,3] and [3,3,2], and uniformity modulo 4 by evaluation. The two integer divisibility examples use kernel evaluation.
* `Reverse` checks the plain XOR results, all 81 tapes for each of four fixed residue gadget inputs, and all nine output pairs for each of three other inputs. The frequency is 27 on each canonical fibre element. Its order-one decision checks use q = 1. The review module `Laws` evaluates both SNI and PINI for q = 1 and q = 2 at (n,k) = (2,1). Its tape counts and arithmetic round trip are also compiled evaluations. One more guard evaluates `recB2A 2 1` on two zeros with an all-one tape. Its natural output sum is 2, which would fail weak correctness modulo 3. The examples concerning the empty tape space, zero width and unrestricted probing are kernel proofs.
* `RoundTrips` evaluates the two gadget compositions for both forward programs at each small modulus on one tape per stage. It tests arithmetic inputs (m,s) and Boolean inputs (m XOR s,m) for 0 ≤ m,s < q. The two larger parameter instances and the two nonexistence statements are kernel proofs.
* `Factors` evaluates cost functions on the stated grid and actual adders on the smaller grid. The all-zero conversion at (2,3,5) is an evaluation. The corresponding sign test and both eight-share cost pairs are kernel proofs. With one worker the library `Factors` profile reported 239 ms of type checking. The original tests `Factors` and `Reverse` reported 1.17 s and 913 ms of interpretation. I found no slow kernel decision in this sample. The profiles give elapsed times, without a heartbeat margin.

`Block.expand` generalizes `PINIConv.Rec.run_expand` to an arbitrary value predicate. Its call uses completeness only through `readsRands_of_complete`. The private `trim_requests` overlaps `unpad` in `RecExpand.lean` and adds a size premise. `tape_card` matches the private `PINILimits` helper `card_words`. `canonical_card` has a test predecessor in `P5/Sampling.lean`. The private `canonicalProbing` lifts the proof of `probing_of_isNI` in `Privacy.lean` to arbitrary gadget tapes. The identifiers follow the local convention. `lowShares_toNat` and `residueB2A_output` have only local uses and could be private. Other modules use `seq_output`, `treeSum_plus` and `treeSum_id_pow`.

### Literature and comparison units

The paper descriptions below use the evidence levels in local research note 02. The labels for full text in that note describe its authors' reading.

* Software rows 8, 9 and 14 trace the adder approach from Coron, Großschädl and Vadnala through the logarithmic prefix variant to Barthe et al. (2018). The latter have modular NI addition for 2^w > 2p and a cubic SNI A2B. Rows 16 and 17 attribute quadratic SNI conversions for prime moduli and a separate bitwise B2A for arbitrary q to Schneider, Paglialonga, Oder and Güneysu (2019). Both are direct precedents. Here the forward circuit works for composite q too. Its costs count word gates and uniform words. The reverse residue gadget uses the existing bitwise circuit and charges residue ports separately.
* Rows 18, 20 and 22 and hardware row 2 give the Kyber context of Bos et al., the tables of Coron, Gérard, Montoya and Zeitoun, and D'Anvers's one-hot A2B with the prime case linked to Fritzmann et al. The table entry describes one-bit B2A modulo q and A2B modulo a power of two. The note assigns search evidence to row 20. Its A2B result alone gives no arbitrary prime word theorem. Row 21 records bitsliced addition and both conversions with PINI for prime and word moduli by Bronchain and Cassiers, from search and abstract evidence. Hardware row 7 records word NI in Norga et al.'s X2X.
* Row 23 and §§9 and 10 cover the Dilithium B2A of Coron, Gérard, Trannoy and Zeitoun and related work with Lepoint. The note reports a power-of-two BCZ conversion, a shift and a modulus change, with probing security. It also lists masked rejection sampling. These entries do not specify the complete random source and exactness contract of each implementation. The reported results alone give no counterexample to the fixed uniform word criterion.
* **M.** Knuth and Yao's work on discrete random generation, Lumbroso's *Optimal Discrete Uniform Generation from Coin Flips, and Applications*, and Lemire's *Fast Random Integer Generation in an Interval* concern exact sampling, variable bit consumption or rejection. **M.** The lattice standards give concrete examples of drawing residues by rejection in `SampleNTT` in FIPS 203 and `RejNTTPoly` in FIPS 204. These are samplers. I did not verify a particular B2A implementation's source of masks.
* **D.** A fixed uniform source of size L can sample q equiprobable values exactly when q divides L. Reduction modulo q gives preimage sizes ⌊L/q⌋ and ⌈L/q⌉. Using a wider power-of-two word can reduce this bias. It cannot make it zero for q with an odd factor greater than one. Rejection above the largest whole multiple of q uses a variable number of draws. Generating the masks for a B2A this way changes the tape model. A proof for a sampler also needs a separate treatment of observations during sampling.
* Note 04 §2.2 derives output uniformity for finite additive groups from full SNI. The library already has `OutputsSimulatable.hasUniformOutput`. This pass selects representatives for weak correctness and transports the law to words. The NI rectangle and probing counts need no such law. The search of this project found no earlier matching statement in these notes of the weak-correctness existence equivalence, the two exact width classifications, the two concrete round-trip contracts or the six cost ratios. The elementary sampler divisibility and the general composition argument have independent precedents.

## Improvements

1. Expose the exact natural and word criteria with the unconditional tree decoder. This includes the q = M case for the forward interface and both word compositions.
2. Separate the hypotheses for the proper output projections from full SNI in the output law. Use `fit_of_outputs` to obtain the modulus bound at positive width and state the nonempty probability interpretation explicitly.
3. Give the residue sampler its own cost and observation model. Include the distribution of the number of draws, then connect the sampled ports to the existing composition theorem.

## Not examined

I did not repeat the coordinator's full build, audit or declaration comparison. I did not run every original enumeration, inspect other passes in progress, open external papers or test hardware.

## Not done and open points

Gate and tape optimality, security of a variable-length sampler, and a classification of unrestricted probing for all q > M are **not proved** here. The width criteria concern correctness on canonical inputs. The full SNI argument gives no general NI existence criterion above the alphabet size. The new proofs are in review tests. No library interface changed.

## Sources

* **V.** Local `README.md`, `Masking.lean`, `docs/research/README.md`, the second pass of `docs/directions/P5.md`, the 15 named modules and five named tests. The local review tests `P5/Fold.lean` and `P5/Sampling.lean` supply earlier results.
* **V.** Local research note 02 §§2, 3, 9 and 10 and note 04 §2.2. Further checks use the definitions of `SameDist`, `MaskedCircuit`, `secB2AWord`, `Rec.Strong` and `Rec.Bounds` and the output uniformity theorem.
* **M.** The explicitly marked sampling references above.
* **D.** The review proofs, examples, calculations, evaluations and timings.

## How to check

Run each command separately.

```text
timeout 120 lake build MaskingTest.Review.P5b.Costs
timeout 120 lake build MaskingTest.Review.P5b.Tree
timeout 120 lake build MaskingTest.Review.P5b.Width
timeout 120 lake build MaskingTest.Review.P5b.Laws
timeout 100 lake env lean -j1 --profile Masking/Explore/PINIModQ/Factors.lean
timeout 80 lake env lean -j1 --profile MaskingTest/Explore/PINIModQ/Factors.lean
timeout 80 lake env lean -j1 --profile MaskingTest/Explore/PINIModQ/Reverse.lean
```

## Deviations from the rules

None.
