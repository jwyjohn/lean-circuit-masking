# Independent review of PINI conversion limits, second pass

## Verdict

**Accept with corrections.** The four-gate bound, the three-share word minima and the conditioning bounds hold under their Lean hypotheses. The three-bit circuit uses the low bit of a carry that can equal two. The width-three search bounds depend on compiled runs and paper reductions. Both review modules built by name. One proves the source count used by the search.

## Goal

Check the second pass of `docs/directions/P1.md` against the definitions, proofs, executable searches and project research notes. Check the revised comments from the first pass. References use the merged text at `d704dcf`. Library filenames below are relative to `Masking/Explore/PINILimits/`. Test filenames are relative to `MaskingTest/Explore/PINILimits/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed replacement text |
| --- | --- | --- | --- |
| Wrong | `P1.md` 204 to 210, `Carry.lean` 13 to 16, 32 and 43, `high` and `body` | Arithmetic shares 3, 3, 3 give a low carry of 1. The middle column sums to 4. The integer carry is 2. The XOR of six ones is 0. The report itself gives this example at 334 to 337. | “The high correction shares the low bit of the carry from the middle column. The six pairwise products give this bit by XOR. It suffices modulo 8. Each output keeps bit 0 of its input. Bits 0 and 1 of the first word mask the middle corrections. Bits 0 and 2 of the second word mask the high corrections.” |
| Misleading | `P1.md` 117 and 223 to 237, `Condition.lean` 12 to 18 and 39, `restrict`, `split` | The exported existential states the tape type, decoder correctness and order. The chosen output equation and identity output mapping occur in its proof. At zero input the fibre of output 1 of `evenMaskB2A 1 2` over 1 has size zero. | “Given a correct (t+1)-PINI gadget with additive output, fixing input i to zero gives a correct t-PINI gadget on the reference fibre over any v. The witness uses output wires only and has output i equal to v. The fibre can be empty. With a nonempty finite tape, positive order and a failed rectangle identity at zero, some output varies there.” |
| Misleading | `Condition.lean` 202, 220, 252, 263, the two tape bounds and both `bits_le_randCount` lemmas, `P1.md` 118 to 120 | At width two the one-share identity uses zero words for every order. An empty tape makes pointwise correctness vacuous. A circuit always has a tape. | “For a correct t-PINI conversion on N shares with 1 ≤ t < N and k ≥ 2, the nonempty finite tape has at least 2^(k+t−2) values for B2A and 2^t for A2B. For circuits the respective bounds on k times the declared word count are k+t−2 and t. At width two the gadget minimum is 2^t for 0 ≤ t < N.” |
| Misleading | `Late.lean` 11 to 16 and 63 to 71, `not_isPINI_of_late_second`, `P1.md` 109 and 151 to 161 | Only one observed wire and two ordered outputs are constrained. Correctness alone permits the wire that decodes the input and outputs that wire and zero. | “At k ≥ 3 no correct 1-PINI gadget with a finite nonempty tape has an observable w = o(u(a,r),b) and outputs (p(t(a,r),w),v(a,r)). The functions u, t and v are arbitrary. Each of o and p is XOR, AND, OR, addition or either subtraction. Other wires are unrestricted.” |
| Misleading | `P1.md` 104 to 108, 129 to 136 and 250, `Gates.lean` 15 to 17, `Four.lean` `Pair.range`, `Pool.pad` | `A2BCircuit` alone supplies no correctness or security. A fixed input can give only even output values at one position. The proof extends a semantic pool. The signature has no copy opcode. | “The lower bounds concern well-formed, correct two-share 1-PINI word circuits. The witnesses supply these properties. The three-gate A2B bound follows by probing security of the private input encoding. Each output ranges over all words as inputs and tapes vary. Extend the abstract pool to three steps by copying the first raw share.” Use the same circuit hypotheses at 250. |
| Misleading | Tests `Search.lean` 31 to 35, `SearchThreeOneRand0.lean` 13 to 17, `SearchTwo.lean` 20 to 23 and `SearchThreeA2B.lean`, `SearchThreeB2A.lean` 13 to 15, `search` | The engine tests input-only answers first. It represents `x XOR x` by zero and merges sets of functions. A circuit can declare arbitrarily many unused words. | “For positive width the search tests existence up to the gate limit using representatives of sets of distinct local gate functions. It also tests zero gates. The four parts cover the parents at depth three. Any solution with g gates at width at least two admits a realization with at most g−1 random words.” |
| Misleading | `P1.md` 122 to 125 and 321 to 325, tests `expect` | The code checks the first success or absence, and checks a returned witness. It prints level sizes. The lower bound for arbitrary programs also needs coverage. | “At width three, at least five gates in either direction with arbitrary word count, and at least six gates for one-word B2A, follow from compiled evaluation plus paper coverage. Seven gates suffice for one-word B2A by a kernel theorem. The level count 505336 is printed. At width two both minima are kernel theorems.” |
| Misleading | `RandomSpace.lean` 38, intermediate B2A orders | The width-two minima close every indicated order. At widths zero and one one tape suffices. | “For N shares, k ≥ 3 and 1 < t < N−1 the exact B2A tape minimum remains open here.” |
| Misleading | `P1.md` 95 to 97, shift example | Adding a second unused declared word leaves the shifted use unchanged and gives 2^(2k) tapes. A raw word has a probe when it has an input port. | “With one declared random word and a program input for it, using the word only through a left shift by one leaves 2^k tapes and a probe of the raw word. The shifted word has 2^(k−1) possible values.” |
| Weak | `Cells.lean` 12 to 16, `Probe`, `Translates` and `P1.md` 183 to 188 | A raw observation uses a probe. Identity on the tape suffices. The translation bit is existential for each local pair. | “For each local pair, one of the two mask translations works for both mask values. A raw tape probe and a cell probe together need at most the two input indices of that cell.” |
| Weak | `TwoBits.lean` 59 to 74, `Test`, `diagonal` | The counterexample may depend on the chosen operations, operands and output. | “For each allowed program shape there are two-bit inputs and a common value for all tape coordinates on which decoding fails.” |
| Cosmetic | `Late.lean` 35 to 59, `Four.lean` 37 to 48 and 137, `Cycle.lean` 81 | Cancellation is duplicated. Low-bit projection uses the same operation cases at two widths. The one-coordinate equivalence is standard. | “Use a shared join cancellation lemma and projection lemmas with target width h ≤ k. Define the one-word equivalence as `(Equiv.funUnique (Fin 1) B).symm`.” |

### Checked and found correct

* Both four-gate theorems include every input layout and declared tape length of the stated two-share word model. The four-gate witnesses at width two have one word each. At widths zero and one direct wiring attains zero gates.
* The three-share circuits meet the four word minima. The independent-layer proof applies to the whole observation family, including raw random inputs.
* The conditional construction and the cardinality induction handle their different nonemptiness requirements. The width-two minima include order zero.
* Both paper reductions preserve existence in the positive-width searches as used. The finite search results have a narrower evidential scope than the gate theorems.
* The revised first-pass text gives the nonempty tape and universe restrictions, the width range for the one-bit A2B construction, the endpoints for PINI and SNI, and the sufficient condition using `ProbesAvoidOutputs`. The guards in `Checks.lean` include both the fixed-share equality and the failed even-invariance test for the partial construction.

### What a gate and a random word count

`Masking/Explore/A2BCost/Model.lean` defines `A2BCircuit k` as
`MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2`. Both directions use this type. The program has an arbitrary number of inputs. Its source map has type
`Fin inputCount → (Fin 1 × Fin 2) ⊕ Fin randCount`. Repeated, reordered and omitted sources are possible. `WellFormed` requires each output selection to be `some`. The default `none` wire gives a constant observation. `Complete` would require every source to have a port.

`size` counts every program line once, including constants, unary gates, shifts by zero and unused gates. Inputs, repeated references and output selections cost zero. An emitted operation with the value of an earlier wire costs one. The count measures word operations. It gives no Boolean gate count. A declared random coordinate contributes a factor of 2^k even when the program ignores it. Several ports mapped to the same coordinate read the same word.

In `Four.lean`, `safe_trace` gives the necessary one-wire matching property. The pool may expose raw sources that the program omits. These sources are safe by keeping the tape unchanged and, for a share, keeping its own index. `Step.copy` and `Pool.pad` preserve earlier functions. This proves the short-program implication without creating a new program. A deterministic output makes its partner deterministic by cancellation. Locality then forces a rectangle identity contradicted by inputs 0 and 1.

`no_plain` allows an arbitrary deterministic transform of the second share, including a right shift. For two mixed steps the proof covers parallel and chained shapes. `safe_chain` excludes the initial AND and OR only in the chained case. A positive final shift misses the all-ones word. In the remaining cases restriction to two low bits commutes with the operations. Setting all tape coordinates equal is valid because correctness holds for every tape. The final table allows six binary choices, negation and complement. The proof uses the three candidate earlier wires retained by the structural argument for the partner.

`isLeast_size_isPINI_a2b_two` and `isLeast_size_isPINI_b2a_two` impose no one-word restriction. The existence lemmas supply the upper bounds. The interface form includes `WellFormed`. For these conversions correctness and full order already force it at positive width, by the review theorem `output_positions`.

In `Late.lean`, `d = true` selects A2B and `false` selects B2A. Correctness uses `join (!d)` on the input. The width-two witnesses use XOR followed by reversed subtraction for A2B, and addition followed by XOR for B2A. The statement excludes these output equations even with unconstrained preprocessing. It gives no general four-gate exclusion at width three. To see the role of PINI, take `u(a,r) = a`, `w = join (!d) a b`, `t = v = 0`, and final XOR. Correctness holds and the observable decoded input prevents 1-PINI.

### Layers and the three-share minima

`Layers.Match i j f g` requires one tape permutation matching both values for every pair of inputs agreeing at i and j. In `Valid`, one internal wire gets one index and two get up to two. A mixed request keeps its prescribed output index and allows one more. Two output requests keep both prescribed indices, including equal ones. These are joint requirements. Two marginal laws alone would not suffice.

`Valid.comp` uses the product tape. The earlier permutation matches the needed intermediate values. A later permutation can depend on the earlier tape. The resulting triangular map is bijective. A cross-layer pair uses the mixed clause. Intermediate values may be tuples. `Valid.isPINI` needs the equivalence to the actual tape, coverage of every wire and equality to the actual outputs. The proof covers smaller budgets too.

`Independent` permits arbitrary flips of two distinct masks by one permutation. Three masks can have XOR zero. `valid_cells` treats same-cell, distinct-cell and raw-tape cases separately. `cycleTwo_isPINI` applies this single-layer result directly. `cycleThree_isPINI` invokes `first.comp (second d)` with the original word and correction at each position. Both proofs supply full wire and output tables. The `run_tac` blocks construct reflexivity terms for the kernel to check. The use of actual program equalities matters because the cell predicates alone say nothing about omitted wires.

The four `isLeast_randCount` sets range over all well-formed, pointwise correct `MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3` with order-two PINI in the named direction. They impose no gate bound, fixed layout or completeness. `cycleTwo` has 22 gates and one declared word. The three OR terms have the same XOR as the pairwise products. Both conversions work. `cycleThree d` has 84 gates and two words. The two masked corrections account for the middle and high bits modulo 8. The positive-order lower bound gives one word at width two. The full-order bound with two masks and width three gives two words. The minima concern declared words. For example, the width-three circuit declares six bits and selects four mask bits.

### Conditioning and endpoints

Write N for the total number of shares. In `Condition.restrict`, N stays fixed. `fixInput` updates coordinate i before decoding. The reference fibre counts tapes at the all-zero input. Matching permutations for inputs with share i fixed identify the corresponding fibres. Including i in a request costs at most one extra index. The proof transports the joint observations back to the reference fibre. No nonemptiness premise is needed for this implication.

The induction uses `[Nonempty R]` and `[Fintype R]`. Wire equality is decidable. The numerical gadget bounds take `W : Type`. The two least-value sets at width two and both PINI versus SNI comparisons take `R W : Type`. With an empty domain every tape count is zero and pointwise equalities hold vacuously. For `split` the failed law uses the four corners formed from zero and a common value a at distinct free positions. Each conversion uses a = 1. Width at least two separates 2 from 0. Each chosen branch contains its witnessing tape. The proof sums disjoint fibre counts. It does not require equally sized fibres.

| Case | Consequence |
| --- | --- |
| N = 0 or 1 | No positive t satisfies t < N. Empty sums and XORs give zero. One share admits the identity at every order. |
| k = 0 or 1 | XOR and addition agree. One tape, hence zero declared words, suffices. |
| t = 0 | PINI is automatic. Both width-two minima equal one for N = n+1, including n = 0. The construction uses zero masks. The lower bound is positivity. The A2B bound extends trivially to order zero. |
| t = 1, 2 ≤ k, 2 ≤ N | B2A gives 2^(k−1), exact by `isLeast_card_isPINI_one_b2a`. A2B gives 2, exact for k ≤ N by `isLeast_card_isPINI_one_a2b`. With two shares the full-order formula applies also when k > N. |
| t = N−1, N ≥ 2, k ≥ 2 | The full minimum has exponent (k−1)(N−1) in both directions. It exceeds the B2A exponent by (k−2)(N−2) and the A2B exponent by (k−2)(N−1). Both gaps vanish at k = 2. |
| t ≥ N, N ≥ 1 | Full order already implies every order by `IsPINI.each_order`. The simulator may request all indices for larger budgets. The lower bounds cannot grow indefinitely with t. |

The word inequalities follow from `Fintype.card (Fin c.randCount → BitVec k) = 2^(k*c.randCount)`. They need correctness and PINI and apply even without `WellFormed` or `Complete`. At width two, `evenMaskB2AAt` and `evenMaskA2BAt` attain 2^t values at each allowed order. Their output-only design is admissible in the gadget minimum.

The two `exists_isLeast_isPINI_isSNI` theorems quantify over two separate minima a and b and give b = 2a for k ≥ 1. The other theorems in `Tight.lean` give the numbers 2^(k−1) and 2^k. The report correctly compares tape cardinalities. The ratio corresponds to one bit. It makes no assertion about the ratio of circuit costs. At width zero both cardinalities are one.

### Search coverage

**D. Reduction to bounded random inputs.** Map both recursive supports through `src` before counting. Changing an absent input would preserve the outputs and change the input decoding. If the supports were disjoint, changing one random coordinate could change at most one output. Cancellation fixes it as well. Varying coordinates successively gives deterministic outputs. Prescribed locality makes the outputs functions of the corresponding shares. On the corners (0,0), (1,1), (0,1), (1,0), the two diagonal totals in the output group must agree. A2B requires 2 and 0. B2A requires 0 and 2.

The review theorem `source_bound` proves a stronger intersection statement for these two-share circuits. At zero input the even-word invariance forces the second output to vary. If the random supports were disjoint, a tape could take the first support from one run and the second from another. Trace congruence would preserve those respective outputs. Correctness and cancellation give a contradiction. The proof also establishes both share memberships. Applying `A2BCost.card_union_support_le` leaves at most g−1 distinct random sources for g gates. The underlying output-position lemma uses a simulation of all outputs except i and a change to input i. Correctness and `MixedPINI.FixesShare` force just the remaining output to change. This rules out both default outputs and coincident positions at positive width and full order.

Pruning to these cones keeps a topological subsequence. Renumbering and identifying aliases preserve each retained function. Removing an unused word divides every histogram multiplicity by 2^k. This preserves the distribution equalities even at the prescribed indices. Adding independent unused words reverses the scaling. New raw inputs are local to their own index or to the empty set. The default observation is constant. Thus a solution through g gates is represented with g−1 declared words for the bounds used here. This last program transformation remains a paper argument.

**D. Fixed layout.** The initial wires are the two shares followed by m independent words. Each gate can use any earlier wire. The engine offers every k-bit constant, complement, negation, both fixed shifts from 1 to k−1, XOR, AND, OR and addition on unordered distinct pairs, and subtraction on ordered distinct pairs. A shift by zero aliases a wire. A shift by at least k gives zero. Identical operands give zero, an alias or a left shift by one, which gives zero at width one. These replacements cost at most one gate. A shortest realization can drop repeated functions and must use its last gate as an output.

The least significant digits of a row are the tape words, followed by input 1 and input 0. The ripple sum and complemented addition with carry one implement addition and subtraction modulo 2^k. The low plane filter is necessary at positive width. Parity counts for all nonempty masks give all nonconstant Walsh coefficients by B−2C, with B the block length. The omitted coefficient is B. Orthogonality recovers every histogram entry. The packed counter adds adjacent w-bit fields with sum at most 2w, which fits in 2w bits. The two repetition masks copy disjoint blocks or groups. This implements the two locality tests.

At order one the internal test permits either share. Output j must be local to j. The two outputs may be input or gate wires. They must be distinct functions since the decoded secret can be one. The partner map is an involution, so an array with unique functions has at most one partner. `roles` returns the first admissible ordering, trying the reverse when necessary. This suffices for existence. All stored gates are local and locally equivalent continuations depend only on available functions. The hash is order independent. Within a bucket `sameSet` checks full function equality. Cache eviction only repeats a calculation. At a limit of five gates the four runs partition the depth-three parents by zero-based index modulo four. The parent lists have the same construction before the split. Overlap among depth-four children is harmless.

### Evidence by row

| Report rows | Evidence and exact scope |
| --- | --- |
| 103 to 112, 114 to 115, 117 to 120 | Kernel theorems, subject to the qualifications above. The gate, word and tape minima use distinct sets. |
| 113 | `CycleSearch` filters 27 maps by `buildOk` and both implementations. Six survive and each is injective, hence they are exactly the permutations. Guards test order two for each and separately for `cycleTwo`. Enumeration of all variants adds information beyond the named theorem. |
| 116, 216 to 219 | `CarryA2B` and `CarryB2A` print size and guard the builder, correctness and `fastIsPINI`. The results for the named circuits also follow from general proofs. The checks exercise another computation of the same properties. They supply no extra proof of the layer argument. |
| 121 | `Orders.pairs` compares every ordered pair, including equal indices, with the input having all other positions zero. This suffices by transitivity. Both two-mask checks and the count four are positive. The one-mask checks are negative. The positive laws follow from the construction. For these output-only gadgets the width-two lower bound also excludes the one-mask case. |
| 122 | `inputsAgree` uses A2B (2,1), (3,1) and B2A (2,2) in (width,words) order. `localityAgrees` uses A2B (1,2), (2,1), (3,1) and B2A (2,1), (2,0). It covers inputs, the target and one gate on that array. Both directions find zero gates at (1,0), four at (2,1), and no match through three at (2,2). These gate minima already follow from the library. |
| 123 to 125, 419 to 421 | The two three-word runs exclude matches through four gates at width three. Four parts of the one-word B2A run exclude matches through five. These are reported compiled outcomes. The larger conclusions require the paper arguments. `oneWordB2A_isSNI`, `oneWordB2A_isPINI` and the associated cost and correctness lemmas give the seven-gate upper bound. The 48271 parents and four child counts are also printed statistics. |

**Review checks.** `MaskingTest/Review/P1b/Sources.lean` contains the kernel proofs `output_positions` and `source_bound`. In `Boundaries.lean` the fibre sizes, middle-column calculation and one-share identity at arbitrary order are kernel examples. The guards compare every candidate operation on inputs and target with `wordInterp`, the low plane, partner inversion and direct histograms in both directions at (1,0), (1,1), (2,0), (2,1), (2,2), (3,1). They also compare all 256 one-bit functions of two shares and one tape bit against the histogram test. These compiled checks passed.

### Literature comparisons

All paper descriptions here come from the indicated local notes. Confidence labels in those notes describe the project's earlier search.

* **Gates and the late-input exclusion.** Note 02 §2 and note 04 §5 report Goubin's one-word first-order conversions at seven B2A operations and 5k+5 A2B operations for positive width. Coron, Großschädl, Tibouchi and Vadnala give logarithmic A2B by parallel prefix. These are upper bounds. The four-gate minima specialize to width two in the stated word signature. Note 04 §4 describes Biryukov, Dinu, Le Corre and Udovenko's search for masked Boolean AND under a different operation set and observation criterion. The project search found no earlier matching lower bound or late-input exclusion.
* **Three shares and layers.** Note 02 §2 lists Vadnala and Großschädl's second-order tables, including the 2015 three-share variant. It also reports five words and 31 instructions for Hutter and Tunstall's order-two B2A, with limited proof evidence. The original CGV14 proof uses a different share requirement. Coron and BCZ provide general SNI constructions. Bronchain and Cassiers give bitsliced PINI conversions and addition. Note 03 §3.2 attributes general PINI composition to Cassiers and Standaert. None of these entries gives the two exact small-width port minima, the six-map classification or the particular two-layer certificate.
* **Randomness.** Note 04 §1.1 reports Belaïd et al.'s bounds of d bits for d ≥ 2 and d+1 for d ≥ 3 for binary private multiplication by compression. The finite-field work in §1.2 uses its own algebraic hypotheses. The project's observable-randomness NI product bound of ⌈d/2⌉ and full-order SNI refresh count in §2.2 are local derivations. These hypotheses differ from conversion PINI with prescribed output indices. Notes 02 §7 and 04 §5 report no conversion randomness lower bound in their search. The earlier local full-order and order-one theorems supply the endpoints and the two SNI comparisons. I found no matching external statement of the conditional induction or the all-order width-two minima in the notes.

### Proof hygiene

The four `decide +kernel` blocks in `TwoBits.lean` are the main measured cost. A 60 second profile expired. A single-worker profile completed within 240 seconds. Lean reported 71.9 seconds of cumulative type checking, with four large entries of 24.4, 20.7, 13.2 and 13.5 seconds. These measurements depend on machine load. They give no heartbeat margin. The 413.65 second interruption in the direction report concerns another calculation. The current layer proofs avoid whole-circuit PINI reduction.

A single-worker profile of `CarryProof.lean` reported 50.4 seconds of cumulative type checking. The largest individual entry was 19.6 seconds. The eight consecutive row checks each took about 2.4 to 2.7 seconds. The long compiled search modules account for separate costs. The report records an initial 672.76 second partition and four final runs below 466 seconds each.

`TwoBits.pick` and `lastOp` occur in the public test predicate and in the structural proof. Keep that dependency visible. `Carry.product`, `middle` and `high` are builder details with no independent contract. They could be private in a future interface that exposes only the body and circuit. The short tactic blocks check definitional equality and repeat the same goal-assignment pattern. Names follow the surrounding library. `a2bWires_isPINI` is subsumed by `PINIJoined.wiring_isPINI k 1` in the merged library. A shared low-level lemma would avoid a dependency on the joined results.

## Improvements

1. Complete the Lean reduction from arbitrary input layouts to bounded standard layouts. Use `source_bound` and prove histogram preservation under pruning and tape projection.
2. Certify the finite enumeration by a kernel-checkable certificate for each distinct function set and its successors. Include the low-plane filter, assignment test and four parent classes. This would settle the evidential gap at width three.
3. Export the witness equations of `Condition.restrict` and a lemma for inhabited fibres. This would let later proofs use the conditional output law directly when comparing intermediate orders.

## Not examined

I did not rerun the long searches, validate the printed level counts against a new run, repeat the coordinator's mechanical checks or read external papers. I found no discrepancy with the coordinator's concrete circuit checks.

## Not done and open points

**Not proved** in this review are the program pruning construction, complete search correctness, exact width-three gate minima, general intermediate-order minima beyond the stated cases and optimal three-share gate counts. I made no change to library declarations or existing reports.

## Sources

* **V.** Local texts read in this session include `README.md`, `Masking.lean`, `docs/directions/P1.md`, `docs/reviews/P1.md`, the second-pass library and test files listed above, and `Masking/Explore/A2BCost/Model.lean` and `Support.lean`. I read the relevant added declarations in `Tight.lean` and the search primitives in `MaskingTest/Explore/A2BCost/Search.lean`.
* **V.** Local research sections read in full include `docs/research/02-conversion-algorithms.md` §§1 to 3, 7 and 8, `03-security-notions-and-composition.md` §3.2 and `04-lower-bounds-and-complexity.md` §§1.1, 1.2, 2.2 and 5. These labels apply to the local sections. The first-order AND comparison uses the entries at the start of note 04 §4.
* **D.** Review lemmas, scope checks, counterexamples and coverage analysis.
* **M.** No additional literature claim from memory.

## How to check

Run each command separately at the repository root.

```text
timeout 150 lake build MaskingTest.Review.P1b.Sources
timeout 120 lake build MaskingTest.Review.P1b.Boundaries
timeout 240 lake env lean -j1 --profile Masking/Explore/PINILimits/TwoBits.lean
timeout 145 lake env lean -j1 --profile Masking/Explore/PINILimits/CarryProof.lean
```

## Deviations from the rules

None.
