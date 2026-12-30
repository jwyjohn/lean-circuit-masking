# Sixth review of the PINI conversion circuits

## Verdict

**Accept with corrections.** I found no false main Lean theorem or incorrect measured cost. The independent compiled checks reject order-two SNI for both direct A2B trees at three shares and width one. This case lies outside the unrestricted guarantees of the sixth pass. The joint simulation, family prices and nonlinear depth results hold with the conditions in their Lean statements. The text needs those conditions and the hypotheses for optimal splitting.

## Goal

Review the sixth pass through commit `9c2a1da`, including its development commits. Check the contracts and prices of the actual programs against `docs/directions/P2.md`. Library files below are in `Masking/Explore/PINIConv/`. Original tests are in `MaskingTest/Explore/PINIConv/`. Review tests are in `MaskingTest/Review/P2f/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `P2.md` 1266 to 1271, explanation of `Split.optimal` | Dependence only on node size does not imply increasing successive differences. The text refers to an inequality without stating it. The kernel proof `split_example` in `Boundary.lean` uses a nondecreasing charge of 1 through size two and 4 thereafter. The balanced costs at sizes 2, 3 and 4 are 1, 5 and 6. At six shares the midpoint costs 14 and the split (4,2) costs 11. | “Assume `Split.Charge g f`. In particular, `f 2 + 1 ≤ f 3` and `2 * f (i+1) + 1 ≤ f i + f (i+2)` for `2 ≤ i`. Then the successive differences of `treeSum f` increase by at least one from size one. The balancing and allowance conditions transfer this bound to g.” |
| Misleading | `Joint.lean` 10 to 14, `JointTransfer.lean` 28 to 33, `P2.md` 1149 and 1176 to 1181 | The introduction omits the total budget. For n = 2, k = 1, take output wire 1 as a charged probe and request position 0. This satisfies `Early`. The two observations determine the sum, which varies with either input share held fixed. Also, `Direct.Joint` still requires `Early` for zero probes. | “For p charged probes and a set O of output positions with `p + O.card < n`, `Direct.Joint` needs `Early p O`. The simulator reads at most p input shares. For p zero, `Core.joint_simulation` and the output projection theorems cover every proper projection.” |
| Misleading | `Family.lean` 64, `directA_family`, `P2.md` 955 to 957 and 1188 to 1189 | With one share and positive width the only output equals the input. The order-one output request has zero input budget. `direct_one` in the review proves the exact exception. The results table gives the right restriction. | “Every member of `DirectA` has PINI at every order and SNI at `min 1 (n-1)`. At two or more shares both direct trees have 1-SNI at every width.” |
| Misleading | `StrongPair.lean` 107, `strongWithPair_family` | The comment can be read as selecting the refreshed sparse circuit for the gate minimum. At (2,1) the guard in `Boundary.lean` gives 17 gates for `cgvA2B` and 30 for `strongSparseA2B`. Both minimum expressions include `cgvA2B`. | “Compare `cgvA2B` with `strongSparseA2B` for gates and with `strongPairA2B` for words. Each comparison gives the minimum over `StrongWithPair`.” |
| Misleading | `DepthPrefix.lean` 144, `linear`, `DepthMasks.lean` 165, `mask`, `DepthGrowth.lean` 61 to 63, `comparison` | `Depth.refresh` preserves the peak. The whole adder adds `ksRounds k + 1` nonlinear layers. At (2,4) the mask subtree has depth zero and the final adder raises it to three. At (1,6) both A2B depths are zero. | “`linear k` counts the nonlinear layers of one addition with pairwise XOR refresh. For at least two shares the final B2A addition contributes `linear k` layers. The direct A2B saves nonlinear depth over `recA2B` exactly for `2 ≤ n ∧ 6 ≤ k`.” |
| Misleading | `DepthCall.lean` 39, `Cert` | The definition includes no `Complete` or `WellFormed` field. With zero shares, the hypothesis of input peak one is impossible. The kernel example in `Boundary.lean` proves `Cert c 1 b` for every b in that case. `Cert.depth` uses peak zero, which always occurs. | “For every input vector of peak a and random ports of depth zero, every gate has depth at most b and the output peak equals b.” |
| Weak | `P2.md` 1320 to 1328, status of full-order SNI | The open point accurately describes the induction in this pass. The independent guards in `Dense.lean` and `Sparse.lean` give new evidence about the programs themselves. | “Compiled evaluation of `fastIsSNI` at (n,k,t) = (3,1,2) returns false for both direct trees. The conditional joint theorem and the order-one result still apply.” |
| Weak | `DirectOutput.lean` 200, `Core.two_sni` | The sum determines the second output when comparing equal secrets. The proof also uses PINI and input privacy to remove the remaining dependence. | “The first position is free. Correctness fixes the last position for equal secrets. PINI and input privacy make each position simulatable without inputs.” |
| Weak | `SplitMinima.lean` 55 and 66, `direct_minima` and `pair_tape_minimum` | The values are costs of actual circuits. Each set being minimized consists of numbers generated by `Attains`. The report specifies the recurrence and states that the reversed sparse construction is absent. | “The actual midpoint costs attain the minima of the corresponding ordered split recurrences.” |
| Cosmetic | `RegisterErasure.lean` 62, `cases_wire`, and the depth modules | The proof repeats the split provided by `Wire.lastCases`. The 39 public anonymous `Back` instances lack individual doc comments. `Depth.Range` and `Depth.mask_cert` have only local uses in the reviewed sources. | “Use `Wire.lastCases` in the proof of `cases_wire`. Document the instances with the fragment whose accepted suffix preserves the prefix. Give `Range` and `mask_cert` private visibility when no public use is intended.” |

### Checked and found correct

* The two direct trees have input-independent proper output projections and uniform full output on the XOR fibre of each sum. The joint result imposes an additional output restriction when probes are charged.
* The erased circuit is definitionally `pairRecA2B`. All four new port, correctness, PINI and probing contracts for each interval construction have the stated domains. The final refresh gives the asserted SNI order.
* All measured pairs and nonlinear depths agree with the supplied numbers. The strict comparisons, split recurrences and family tables agree with their statements.

### Simulation and its domain

`Direct.Core.Sound` quantifies over every permitted starting state with known operands, a valid zero wire and space for the fresh block. The left list has n entries. The right list has n−a entries and receives a leading zeros. The step charges `prefixGates n k - op.saved a` and `prefixRand n k`. It returns n known wires whose XOR is the sum of the operand XORs. For p probes of the new region and O selected positions below total n, it permits extra sets X and Y of at most p indices **each**. The two lists use O together with X and O together with Y. A single common extra set for the final simulator requires the child arguments.

`initial n` contains all positions except the last when n is positive. The refreshed left child absorbs the left requests. Zero padding leaves the same initial projection of the right child. The recursive tape permutation matches this projection. For equal decoded inputs, correctness fixes the remaining coordinate. PINI and `Simulatable.empty_of_dec` then remove the input indices from proper output observations. `Core.outputs` gives `OutputsSimulatable` at n−1. The proof of `Core.uniform` uses share bijectivity and input surjectivity for positive n. The empty case has one output vector and decoded sum zero.

`Early p O` allows every index below `n/2` and every index with at least p+1 positions after it. P can contain any wires, including designated outputs charged as probes. The theorem counts requests before the wire union. `Core.joint_simulation` asks for pairs of output ports and indices, with total at most n−1. It tests `Early` on the projected indices only when P is nonempty. The right child pays for both its internal probes and the extra right requests from the core. With no requested right output, PINI suffices. Otherwise the later positions give strict room for that child. Raw input probes are charged separately.

At three shares, one probe and one requested position allow only position 0 under this condition. Positions 1 and 2 fail it. At five shares with one probe, position 2 is also admissible. At three shares and zero probes even position 2 is covered by the projection result, though it fails `Early 0`. With at most two shares no mixed request fits below n. At n zero the strict budget has no instances and the order-zero contract covers the empty request.

**Kernel checks.** `Boundary.lean` proves `direct_one` for both trees. At zero shares or width zero every input vector is equal, so every order works. At one share of positive width, correctness fixes the sole output. Simulating it from zero shares would equate the outputs on constant zero and one. With at least two shares the two library results apply. Width one therefore gives a genuine distinction between orders one and two at three shares.

**Compiled checks.** Both trees at (3,1) use 12 random words. Their input and tape space has `2^15` pairs. Each independent order-two guard returned the expected negative decision. The checks verify the decision on the compiled program. The tests do not supply a kernel proof of its value. The example in the original report concerns the strict budget of the induction. It does not identify a particular failing observation.

### Erasure and interval products

`Erase.lower` starts with the identity on input ports. For a register it extends the map by the image of argument zero. For an ordinary gate it maps every argument, emits the gate once and lifts the old wire indices. This handles chains, fan-out and readers of registers. The output uses `Option.map`. A selected register becomes its translated source. An absent output stays absent. The source layout and random word count are unchanged. `Erase.onto` gives a representative for every surviving wire. `Erase.trace` preserves its stable value under `regInterp I`.

* The signature is in universe zero. `eraseRegisters_valid` takes both `WellFormed` and `Complete`. It allows different input and output share counts. `eraseRegisters_implements` assumes `Inhabited V` and the original implementation equation.
* `eraseRegisters_isPINI` requires equal share counts, `Inhabited V`, `Fintype V`, `DecidableEq V` and `Fintype κ`. The original hypothesis uses `c.glitchExt` at the same t. Stable observations are included in that extension. The surjection respects the designated outputs, including aliases. The theorem transfers PINI to the plain circuit.
* The translation recognizes opcodes. Only the cost statement requires `c.isReg = isRegGate c.program`. Under that premise the new size plus the marked count equals the original size. The tape equality alone is definitional. `pairRecA2B n k = eraseRegisters (PINIMixed.robustRecA2B n k)` holds by `rfl` in `Boundary.lean`.

Both `pairRecA2B` and `strongPairA2B` have all input and random ports and valid outputs. The implementations give the XOR of the outputs equal to the input sum on every tape. Both have PINI at every t. The probing theorems assume arithmetic input sharing on n+1 shares at order n. The refreshed version uses the NI of the erased tree and the SNI of the final refresh. Its SNI order n−1 is zero at n = 0 and n = 1. I found no claim of positive-order SNI for the unrefreshed interval tree. The guard at (2,2) rejects order one. Its eight-member family promises SNI at zero only.

Let R be `ksRounds k`, p the number of unordered pairs at the root, F the sum of pair counts at all internal nodes and H the sum of their sizes. In `SplitSums.lean`, T is the sum of the numbers of set bits for indices below n. Then `F = n*(n-1) - T`. H sums one plus the binary digit length over positive indices below n. F and H vanish at zero and one. F equals p at two and exceeds p from three.

`merge_random_words` gives three pair blocks for the direct merge and two for the interval merge when R is one. Each further full round adds three or two blocks. This includes widths zero through three where R is one. The interval counts are `20*R*F + 7*R*H` gates and `2*R*F` words. Relative to the dense tree, adding n−1 to the interval size gives the dense size plus `6*R*F + 2*(R-1)*H`. The strict gate increase and strict word decrease both start at two shares. Three times its tape equals twice each direct tape even at zero cost. The upper coefficients are 20 and 2 against `n^2 * (Nat.clog 2 k + 1)`. Each `Rec.Bounds` also gives `R*n^2 ≤ 2*cost` when n is at least two.

The final refresh adds 2p gates and p words. It leaves a saving of `R*F` words against `strongSparseA2B`. The strict word saving and gate increase against that circuit both require exactly n ≥ 2. Against both unrefreshed direct trees the word saving is strict when `R*F > p`. For n ≤ 1 the tapes are empty. For n = 2 the counts tie through width three and differ from width four. For n ≥ 3 the saving holds even at width zero. The resource counts are syntactic at these small widths.

### Nonlinear depth

`nonlinearCost` in `ExactDepth.lean` assigns one to AND, OR, ADD and SUB. Constants, complement, negation, shifts and XOR cost zero. The mask builder uses subtraction from zero. The certificate measures the maximum over all emitted gates, including unused gates. `Env` assigns depths to identifiers and zero to random ports. `Good` and `Back` relate the accepted trace to its prefixes. `Check` bounds the new fragment and its result. `Rows` carries a list length and its peak. `Cert.call` embeds these facts in a surrounding bound. The diagonal products give attainment in `mul` for positive row count. Shifts and the entire XOR refresh preserve that peak.

Write `h = Nat.clog 2 n`, `M = max (R+1) (2*R-1)`, `L = R+1`. All five exact theorems concern `MaskedCircuit.depth nonlinearCost`. Their values are zero for n ≤ 1. At n ≥ 2 the four A2B split equations take the maximum of the child depths plus M for `recA2B` or L for `xorRecA2B`, `piniRecA2B` and `sparseRecA2B`. The results are h times this increment. The B2A uses the dense mask tree at n−1 and adds L. At powers of two with exponent j the B2A multiplier is j for j ≤ 1 and j+1 thereafter. Widths zero, one and two have M = L = 2.

`Depth.comparison` gives the equalities among the last three A2B programs and a saving of `h*(R-2)` over the first with truncated subtraction. `Depth.Growth` gives the common upper bound `4*h*(Nat.clog 2 k + 1)`, logarithmic growth in n at each fixed k and logarithmic growth in k for each fixed n ≥ 2. The report labels the depth table correctly and explicitly leaves unit gate depth open in this pass.

### Splits and family minima

`Split.Attains` permits an independent choice at every node. A leaf has size zero or one and costs zero. Internal children must both be positive. A single g charges every node. `Charge.balanced` evaluates g at the midpoint with the larger child on the left. `allowance` bounds any saving at another split by the excess of the larger child over that midpoint size. The two slope conditions in the finding give the inequalities used to move a share between children. `optimal` proves both attainment and a lower bound. There is no uniqueness claim.

The direct gate and tape charges use `(dense k).gates (a+b)` and `Direct.words k (a+b)`. The interval tape charge is `2*R` times the pair count of the node. The actual midpoint builders realize all three prices. The sparse recurrence subtracts the left size from the dense node charge. Its minimum puts the larger child on the left. The emitted sparse program puts the smaller child there at an odd split. `sparse_gap` gives `minimum + H = actual size + 2*T`. At three shares the difference is one. These proofs do not build circuits for every split sequence.

`Price.Family` gives `Conv.Valid` with the actual costs for every member, SNI at the stated order and two separate `IsLeast` results. `Family.witnesses` supplies a valid circuit for each resource. For A2B, C denotes `cgvA2B`, S denotes `sparseRecA2B` and P denotes `pairRecA2B`. A refreshed candidate has one full output refresh.

| Family | Listed circuits | SNI order | Gate finalists | Word finalists |
| --- | --- | --- | --- | --- |
| `Strong` | `xorRecA2B`, `recA2B`, `ksCgvA2B`, C, refreshed S | n−1 | C, refreshed S | C, refreshed S |
| `DirectA` | `Strong`, `piniRecA2B`, S | min(1,n−1) | C, S | C, S |
| `WithPair` | `DirectA`, P | 0 | C, S | C, P |
| `StrongWithPair` | `Strong`, refreshed P | n−1 | C, refreshed S | C, refreshed P |
| `DirectB` | `xorRecB2A`, `recB2A`, `ksB2A`, `bczB2A`, `coronB2A`, `piniRecB2A` | n−1 | `prefixB`, `piniRecB2A` | `prefixB`, `piniRecB2A` |

`prefixB` selects BCZ from three shares and Coron below three. The prices allow ties and coincidences. `StrongAt t` filters `DirectA` by SNI at t. The two prices survive for t ≤ n−1 given SNI of S at t. They hold unconditionally at order one for n ≥ 2. `strongSparseA2B_vs_direct` adds F gates and p words to the dense cost. All four strict inequalities against the dense and sparse unrefreshed programs hold exactly for n ≥ 2. The separate comparison with `xorRecA2B` saves gates from two shares and words from three.

### Evaluation scope and proof hygiene

Each original test passed under its own 90 second limit. Times include startup.

| File | Seconds | Compiled evidence |
| --- | --- | --- |
| `Sixth.lean` | 5.5 | Five actual nonlinear depths via `tableDepth` and two refreshed sparse increments, n from 0 through 5, k in {0,1,3,4,9,16}. |
| `Joint.lean` | 14.9 | Two index inequalities through n = 64 for p from zero through n. Both order-one SNI decisions at two shares for k from zero through three. |
| `WordSaving.lean` | 16.6 | Original registered tape ratio through six shares, both erased costs through five, k in {0,1,2,3,4,8,32}. Correctness and 1-PINI at two shares for k from zero through three. |
| `Balanced.lean` | 4.4 | Every positive root split through 14 shares with midpoint child costs for dense gates, direct words and sparse gates, k in {0,1,3,4,8,32}. Three-share sparse gap at k in {0,3,8,32}. The guard leaves the interval tape model to the theorem. |
| `Family.lean` | 9.2 | Separate minima over eight entries through four shares. Refreshed tape comparisons with the dense and refreshed sparse circuits through five shares. Widths {0,1,2,3,4,8,16}. Refreshed interval correctness and 1-SNI at two shares through width two. All five measured pairs at (4,32). |

The review modules built separately. `Dense` and `Sparse` took 14.3 and 21.3 seconds with 140 second limits. `Boundary` took 6.2 seconds. Its kernel proofs cover the exact order-one boundary, output positions, erasure identity, empty peak premise and split counterexample. Its guards cover the family example and the small SNI decisions. `Costs` took 12.9 seconds. It checks all six sets of four cost pairs, the 864-gate erasure, the four supplied depth triples and the change at widths five and six. It checks the tape identities and strict comparisons for n from zero through four and k from zero through six. No discrepancy appeared. All measured depth checks use the table evaluator.

I found no large kernel enumeration in the new library modules. The small numerical reductions in the split proofs use elementary sizes. Test times give no evidence of a declaration close to a kernel limit. I did not measure individual heartbeat margins. The later `Pipeline.Interval.countsA` in `PINIMixed/IntervalDirect.lean` directly supplies the terms that cancel in the erased count. That module was absent at the start of this pass. I found no material naming conflict.

**Fifth review.** The six edited library files change comments only. `DirectMasks` includes requested tail outputs. `DirectTransfer` specifies correctness, PINI, valid outputs and random ports. `Price` gives the full two-share width-two contract. `DirectBounds` restricts the lower bound. `DirectProgram` uses the actual round count. `SparseXor` distinguishes aliases from new probes. The earlier report now distinguishes the one-split step from the whole child contract, separates the enumeration exponents, states both refreshed thresholds and identifies the printed and kernel decisions. The test substitutions and shared private proofs from the weak and cosmetic findings remain outside the sixth pass. The last open-points paragraph discloses them.

### Earlier work

These comparisons use the local research notes. Parenthetical letters below describe the evidence recorded in those notes for the external sources. Paper operation counts and random draws can use different conventions from the two Lean measures.

* Note 02 §2, rows 8 and 9, reports Coron, Großschädl and Vadnala 2014 at `O(n^2 k)` in both directions (V through SPOG19). The initial probing proofs use at least 2t+1 shares (S). The local `cgvA2B` uses n−1 full-size additions and has cubic cost in n at fixed width. Its SNI theorem is for this concrete builder. Coron, Großschädl, Tibouchi and Vadnala 2015 give a logarithmic first-order prefix A2B with three random words (S). The five nonlinear depth theorems here include every emitted gate of specific high-order programs.
* Rows 12 and 13 report full-order SNI B2A by Coron 2017 and Bettale, Coron and Zeitoun 2018. The cited operation counts are `14*2^n - 12*n - 21` from two shares and `10*2^n - 6*n - 13` from one (S for the formulas). CheckMasks covers generic SNI for both (V). The direct B2A family compares the local gate and word counts of these and four prefix circuits. Its minimum is relative to six candidates.
* Rows 14, 16 and 17 describe BBE+18 with NI addition and a cubic SNI A2B, and SPOG19 with full-order SNI and `O(n^2 log k)` conversions for a prime modulus (V). The separate `SecB2A_q` has `9*k*n^2/2 + 5*k*n/2 - 2*n - 3*k` operations and `O(k*n^2)` words (V). These precedents establish that high-order SNI and quadratic conversion costs already occur. This pass compares concrete word programs modulo a power of two.
* Rows 20 to 22 report the table A2B of Coron, Gérard, Montoya and Zeitoun 2022 at `O(n^2 k)` with probing security (S), bitsliced PINI conversions of Bronchain and Cassiers 2022 (S and A), and the one-hot SNI A2B of D'Anvers 2023 (V). The last uses 96 and 192 random 32-bit words at orders two and three in the cited comparison. The refreshed interval formula gives 43 and 86 at the same word width and share counts. The measurements and the exact port counts need separate labels.
* Note 02 §3 gives the registered PINI adders of Bache and Güneysu 2022 (V) and the hardware PINI A2B of Liu et al. 2024 (A). Note 03 §§1 and 2 separates SNI, PINI and their composition properties. The erasure proof transfers a specified glitch guarantee to ordinary probes and counts the deleted gates. It makes no physical timing guarantee.
* The search of this project found no earlier matching statements for the initial projection induction and `Early` restriction, the exact five nonlinear depths, this erasure map with its cost and two tape ratios, the asymmetric split charge or these finite family minima. The refresh implication and the simulation relations already have local proofs. These comparisons establish no priority.

## Improvements

1. Record the three-share decisions with the joint theorem. Give the exact full-order domain separately from the sufficient restriction on requested positions.
2. Connect each permitted ordered split to a builder with a proved cost. Include the larger-left sparse orientation and its security contract.
3. Use one register count identity for the interval programs and their erased versions. Keep the direct cost and strict boundary guards independent of that proof.

## Not examined

I did not repeat the coordinator's full build, trust audit or general declaration comparison. I did not review later passes, time a fresh build of the entire depth development or read external papers.

## Not done and open points

The rejection at (3,1,2) is **not proved** in the review modules. A general classification of full-order SNI is **not proved** in the sixth pass. General unit gate depth formulas, an emitted circuit for the reversed sparse split and global minima outside the specified recurrences and finite families are **not proved** there.

## Sources

* V. Project `README.md`, `docs/research/README.md`, the sixth-pass section of `docs/directions/P2.md`, the five original tests, the four review tests and the local modules `DirectOutput`, `JointTransfer`, `Joint`, `DirectPrice`, `RegisterErasure`, `WordSaving`, `StrongPair`, `Family`, `Balanced`, `SplitMinima` and `DepthGrowth`.
* D. Contract comparison with the cited local definitions, the fifth review, the six comment changes and the remaining depth statements. The literature comparison uses local notes 02 §§1 to 4, 6 to 8 and 12 and 03 §§1 and 2. No external paper has label V from this review.
* M. No literature claim from memory.

## How to check

Run each command separately.

```sh
timeout 140 lake build MaskingTest.Review.P2f.Dense
timeout 140 lake build MaskingTest.Review.P2f.Sparse
timeout 85 lake build MaskingTest.Review.P2f.Boundary
timeout 90 lake build MaskingTest.Review.P2f.Costs
timeout 90 lake env lean MaskingTest/Explore/PINIConv/Sixth.lean
timeout 90 lake env lean MaskingTest/Explore/PINIConv/Joint.lean
timeout 90 lake env lean MaskingTest/Explore/PINIConv/WordSaving.lean
timeout 90 lake env lean MaskingTest/Explore/PINIConv/Balanced.lean
timeout 90 lake env lean MaskingTest/Explore/PINIConv/Family.lean
```

## Deviations from the rules

None.
