# Independent review of mixed PINI networks, second pass

## Verdict

**Accept with corrections.** The six conversion cells, the network and circuit contracts, the sum thresholds and the registered B2A word minimum agree with their Lean proofs. The width thresholds 5 and 4 concern separate minima over nine pairs. A single pair attains both minima exactly through width 26. The registered design saves one declared word at the cost of one more stage and additional gates and registers. All four review modules built by name.

## Goal

Review the second pass of `docs/directions/P3.md`, the eight new library modules, the five tests and the revised first-pass comments at `d704dcf`. Library filenames below are relative to `Masking/Explore/PINIMixed/`. Test filenames are relative to `MaskingTest/Explore/PINIMixed/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed replacement text |
| --- | --- | --- | --- |
| Misleading | `P3.md` 329 and 405 to 406, `TwoCosts.lean` `twoCosts_lt_carryAdd_iff`, `twoAdder_vs_carryAdd` | The two existential witnesses may differ. At k = 5, `oneWordB2A` with `logA2B` costs (71,6) against (52,5). The gate minimizer uses six words from width 27. | “Among the nine pairs, some pair saves gates exactly for k ≥ 5. Some pair saves random words exactly for k ≥ 4. These are separate minima.” |
| Misleading | `P3.md` 323 and 341 to 343, `Joined.lean` 34 to 40, `Conv.Valid.correct` | The parameter is any predicate on `Conv n k`. At width two the identity has a valid Boolean identity certificate with zero gates and words. Both conversion predicates fail, as checked in `Certificates.lean`. | “The field correct proves the supplied predicate on Conv.ofCircuit c. The six conversion certificates use Conv.IsB2A or Conv.IsA2B.” |
| Misleading | `Joined.lean` 227, `three_words`, `SumCosts.lean` 63 to 65, `convSum_rands_lower`, `P3.md` 333 | Independent tapes alone imply no positive lower bound. At k = 1 identity conversions need no words. The report gives the hypotheses later at 472 to 478. | “For correct word-circuit conversions with common PINI order t ≥ 1, n ≥ 2 and k ≥ 2, independent copies require at least three declared words per addition or round and m+2 per conversion sum. For well-formed complete two-share pairs the sum minimum is m+2 at k ≥ 2 and zero at k ≤ 1.” |
| Misleading | `Joined.lean` 108 to 120, `ConversionUse`, `conversionUse`, `DirectRounds.lean` 204 to 206, `directRounds_performs` | Network privacy has premise t < n. `CircuitFor` is existential at a specified t. The construction needs full certificates. At n = 1, t = 1 the only share can be probed. | “Given the two direction-specific Valid certificates, for each order there is a single circuit for addition and one for each round computation. For a verified direct adder the direct rounds have the same guarantees. In both cases probing privacy holds for t < n.” |
| Misleading | `DirectRounds.lean` 104 to 107, `MNet.Performs.rands` | The field says `N.rands = w`. The declared counts of arbitrary cells have no cardinality constraint. `MNet.card_rand` takes `RandOk` for each cell. The review proves this for verified networks. | “The declared cell word counts sum to w. For a verified network the product tape has (2^k)^w values.” |
| Misleading | `PrefixCosts.lean` 12 to 14, `prefix_interval` and `prefixAdder_vs_carryAdd` | The first interval includes widths zero and one. For n = 2 the direct costs there are (2,0) at both widths, then (16,2) at width two. With at most one share the direct cost stays (n,0). | “At fixed n the prefix costs are constant on each round interval. For n ≥ 2 and k ≥ 2 the direct costs are affine functions of k. Otherwise they are n gates and zero words.” |
| Misleading | Test `BitRegisters.lean` 10 to 11 and 19 to 31, `checks`, `P3.md` 529 to 531 | The formula concerns the two isolated branch bits at each position. Width zero has no `Fin 0` positions and the fold returns its initial zero. The actual loop processes position zero even there. | “At widths 0 through 4 the guards compare each in-range pair distribution at fixed x with the distribution for y = 0. They recombine those formula values. They check actual circuit costs at widths 0 through 8 and actual Implements and robustOne at width 3.” |
| Misleading | Test `Robust.lean` 108, `badGates` | The guards cover widths one, two and three. The last two lists are nonempty. The revised header already states the tested range. | “The A2B argument test finds failing gates at widths two and three.” |
| Weak | `P3.md` 176 to 180 and 527 to 539, `oneRandRobustB2A_cost` | The table supplies both cost vectors. The discussion gives no explicit difference. | “Against robustB2A, oneRandRobustB2A saves one word. It adds 2+8(k−1) gates including 1+3(k−1) additional registers, and one register stage. Subtraction on k is truncated at zero.” |
| Weak | `BitCoupling.lean` 130, `matchResult` | The scope is equality of the first output word at index 0. The second output uses `matchY`. | “For inputs agreeing at share 0, one tape permutation matches all bits of the first output together.” |
| Cosmetic | `Sums.lean` 27, `SumNet.finiteIdx` | The instance field lacks a doc comment. | “The network has finitely many sharing positions.” |

### Checked and found correct

* Every cell instance certifies the concrete circuit, direction, layout, costs and PINI at each order. The extra constant of each general-share circuit is included.
* The direct and conversion networks have the specified round and sum functions, including zero rounds and one operand. The selected outputs, security and costs refer to the same network.
* The two minima, the width and length comparisons, the 24 numerical entries in the adder table and the three-share sum example agree with the formulas. The minima have the stated candidate restrictions.
* `oneRandRobustB2A` uses the actual register operations and `glitchExt`. Its cost, correctness, robust PINI, order-one probing privacy and the two-share word minimum hold at the stated widths.

### Contract and circuit scope

`ConvCircuit n k` has one input and one output sharing. `Conv.Valid` requires `WellFormed`, `Complete`, a predicate on the actual circuit cell, all-order PINI, and equalities for the two declared counts. `Complete` covers every share and random coordinate. Repeated ports remain possible. The concrete cells satisfy `RandOk` by `Conv.ofCircuit_randOk`. The cost comparisons for arbitrary `Conv` values refer to their fields and need no functional hypotheses.

Write j = `ksRounds k` and q = n(n−1)/2. Natural subtraction truncates at zero.

| Certificate in `Joined.lean` | Shares | Gates | Declared words |
| --- | --- | --- | --- |
| `logA2B_cell` | 2 | 28j−1 | 4 |
| `evenB2A_cell` | 2 | 22 | 1 |
| `evenA2B_cell` | 2 | 14+6(k−1) | 1 |
| `ksCgvA2B_cell` | All | (n−1)(6n²+3n+1+(j−1)(9n²−3n))+1 | (n−1)(n+(3j−1)q) |
| `coronB2A_cell` | All | `coronGates n + 1` | `coronRand n` |
| `bczB2A_cell` | All | `bczGates n + 1` | `bczRand n` |

All widths are allowed. At zero shares both decoders give zero. The BCZ proof splits off this case from its positive-share lemmas. Correctness then checks the function at the only decoded input. There is no natural t with t < 0. At one share the guaranteed probing order is zero. At width zero the word space is a singleton even when a program declares positive counts. Above full order a simulator can request all indices when its budget allows it. This adds no probing privacy guarantee. The key schedule has type `ℕ → Fin r`, so an actual schedule requires r > 0 even at zero rounds.

`conversion_networks` and the three specializations expose the network implementations, PINI and both counts at the selected order. An adder takes two independent copies of B, n arithmetic additions and one A. It costs 2gB+n+gA gates and 2wB+wA words. `evenLog_networks` therefore gives 46+(28j−1) and six. Each round adds 8n gates for two rotations and two XORs. Reusing a key selects the same sharing. Separate cells have product tapes. The direct five-cell round rotates the first word, adds the second, applies the key XOR, rotates the second and applies the final XOR. At zero rounds it selects the inputs. `directRounds_eval` concerns decoded cell functions. `directRounds_performs` additionally requires a verified adder and supplies the implementation.

`directCell` declares Boolean addition for an arbitrary two-input circuit. Its certification requires the implementation, PINI, valid outputs and complete input coverage. Both `carryAdd_cell` and `piniAdd_cell` have these for every n,k,t. Their specialized round theorems use the same state and output selection as the conversion path. At n ≤ 1 or k ≤ 1 both direct adders cost (n,0). Otherwise carry addition costs (n²+3n²(k−1), kq) and the refreshed adder costs (n(n−1)+3n²k+1, (k+1)q). Both beat `coronCgvAdder` in gates for every n and k. The word saving is strict exactly for n ≥ 2.

`MNet.Performs` ties typing, Boolean output tags, pointwise implementation, PINI, conditional probing privacy and counts to the specified N and selection. `CircuitFor` promises a well-formed circuit with the same decoded function, costs and PINI order. Its fields omit completeness and the tape bijection. The proof of `MNet.performs` uses `MNet.realizable`, which provides that bijection and pointwise output equality. The review theorem `verified_tapes` derives the cardinality from `MCell.Verified.circuit` and `MNet.card_rand`. The review theorem `common_circuit` takes the witness at n−1, applies `IsPINI.each_order` and `probing_bool`, and retains one circuit for every order. Thus the quantifier order in `ConversionUse` does not obstruct choosing the same circuit.

### Pairwise checks

`TwoB` and `TwoA` select three named circuits each. The same B2A circuit is copied twice, with independent tapes. `twoCosts` projects one resource at a time. `twoGateAdder` chooses `oneWordB2A` and the cheaper output conversion. `goubinAdder` uses `goubinB2AOneRand` and `goubinA2BOneRand`. The first two B2A candidates have equal costs at every width. No comparison optimizes over all PINI adders.

The review theorem `pair_savings` gives the following strict comparisons with `carryAdd 2 k` at all widths. Each gate column specifies the input conversion by size. The words column holds for all three inputs.

| A2B | 7-gate B2A, gates saved | 22-gate B2A, gates saved | Words saved |
| --- | --- | --- | --- |
| `goubinA2BOneRand` | k ≥ 5 | k ≥ 9 | k ≥ 4 |
| `evenA2B` | k ≥ 6 | k ≥ 11 | k ≥ 4 |
| `logA2B` | k = 9 or k ≥ 12 | k ≥ 14 | k ≥ 7 |

At widths 9, 10, 11 and 12 the seven-gate input with the prefix output costs 99, 127, 127 and 127 gates. Direct addition costs 100, 112, 124 and 136. This explains the isolated saving at nine. `twoAdder_minima` gives 16+min(10+5(k−1),28j−1) gates and three words as the two minima. At k = 3 direct addition ties the three-word minimum. At k = 4 the gate minimum is 41 against 40. At k = 5 it is 46 against 52. For k = 26 and 27 the prefix output costs 139 gates at both widths and the loop costs 135 and 140. This checks `logA2B_lt_goubinOne_iff` at the switch. From 27 only a four-word A2B can attain the gate minimum. The theorem `common_minimum` proves the simultaneous attainment criterion k ≤ 26.

For general share counts `prefixAdder_minima` minimizes over Coron and BCZ with the same `ksCgvA2B`. The actual gate counts (BCZ, Coron) at n = 0,1,2,3 are (1,1), (2,1), (12,10), (36,42). The corresponding word counts are (0,0), (0,0), (2,2), (7,11). Both gate formulas have the extra constant. `bczGates_lt_coronGates_iff` therefore also compares the real circuits. `prefixB` chooses Coron through two shares and BCZ thereafter. It minimizes both resources in this set.

The interval for j = 1 is 0 ≤ k ≤ 3. For j ≥ 2 the interval is 2^(j−1)+1 < k ≤ 2^j+1. With n,k ≥ 2 the two divisors 3n² and q are positive. `convAdder_lt_carryAdd_iff` tests (G+2n²)/(3n²) < k and W/q < k for the path's gate and word totals G,W. At smaller parameters the direct cost is (n,0) and both strict comparisons are false. `prefixAdder_cost` and `prefixAdder_vs_carryAdd` substitute the two prefix totals. The interval condition fixes j. The proof never cancels a zero divisor.

### Sums and their thresholds

`directFold` and `arithFold` fold from the right over the selected operands. Their base cases select one Boolean input and convert one input to arithmetic respectively. The successor cases add the head to the sum of the tail. `directSum` and `convSum` use the identity indexing on `Fin (m+1)`. The latter returns to Boolean once. At m = 0 the direct sum costs zero and the conversion path still uses B and A. No empty sum of operands is modelled here.

`directSum_performs` requires `(directCell c).Verified t`. `convSum_performs` requires both directed cells verified at the same t. The selected output of each network implements the modular sum of the m+1 decoded words for every tape. The two `Performs` results give PINI and costs for these same networks. The direct costs are m times the circuit costs. The conversion path costs (m+1)gB+mn+gA gates and (m+1)wB+wA words.

In `sum_threshold`, p ≥ d rules out strict savings, including equality and d = 0. When p < d, strict savings mean m(d−p) > f. The first m is the floor of f/(d−p) plus one. With f = 0 it is one. With f = 6, d = 5 and p = 2 there is equality at m = 2 and a saving at m = 3. At m = 0 strict savings are impossible. Natural division by zero in the unused expression has no effect on the conjunction. `convSum_lt_directSum_iff` applies this arithmetic to any two declared conversion costs and any direct circuit. The proof needs no assumption that an arbitrary circuit computes addition.

`three_words` and `convSum_rands_lower` apply to pointwise correct conversion circuits of common positive PINI order with n,k ≥ 2. They need neither layout completeness nor an explicit well-formedness hypothesis. They apply the positive-order word bound to each separate conversion. They count fresh copies, including two separate B tapes in one addition. They do not bound computations that reuse randomness or perform a different sequence of operations.

`isLeast_convSum_rands_two` takes all well-formed complete pairs of two-share word circuits in the indicated directions with common t ≥ 1. It counts the sum network built from that pair. At k ≤ 1 direct wiring achieves zero. At larger widths the Goubin pair attains m+2. The narrower `twoSum_minima` compares only the nine pairs. Its word minimum is m+2 even at small widths. The gate minimizer has 9m+7+min(10+5(k−1),28j−1) gates. The word minimizer has 9m+17+5(k−1) gates. `twoSum_performs` certifies both.

| Width | First m for a gate saving | First m for a word saving |
| --- | --- | --- |
| 0, 1 | None | None |
| 2 | 4 | 3 |
| 3 | 2 | 2 |
| 4 | 2 | 1 |
| At least 5 | 1 | 1 |

These thresholds in `twoSum_vs_carry` count additions. At k = 2 the gate threshold means five operands. `prefixSum_minima` keeps the same B choice because its coefficient m+1 is positive. `prefixSum_performs` and `prefixSum_vs_carry` give the cost witnesses and both comparisons. For n = 3 and k = 32 the chosen B costs (36,7), A costs (705,90) and direct carry costs (846,96). One addition costs (780,104) via conversion. Two cost (819,111) against (1692,192). This verifies the switch in the word comparison.

### Registered B2A

`RegConversion k` is a two-share `RegisterCircuit` over `regSignature (wordSignature k)` with one input and one output sharing. `Registered.Design.circuit` applies `withRegs`. The observable family is the resulting circuit's `glitchExt` under `regInterp (wordInterp k)`. A primary input or register gives a singleton. Combinational gates propagate the union of the cones of their arguments. The default wire has its own singleton. The per-wire proof in `Design.secure` covers program inputs and gates. The two prescribed output tests use their actual cones and corresponding input indices.

For fixed inputs x,y and tape r, let a = x XOR r. The first branch is (x−r) XOR a. Its bit i is a borrow determined by lower bits of a and r. The second is (a XOR y)−y. Changing bit i of a to the corresponding second-branch bit gives an injective map by lower-bit dependence. On the finite word space it is a permutation. Its value and x determine the observed pair. `matchPair i` is a separate coupling for each i. The construction isolates both branches before the XOR and registers each result. `matchResult` matches the whole first output because its value determines r at fixed inputs. The other output is y XOR r. No single permutation for every internal pair is assumed.

The registered design computes the two shares ((x XOR y)−(y XOR r), y XOR r). `oneRandRobustB2A_valid` supplies well-formedness and complete coverage. `oneRandRobustB2A_isRobustPINI` holds for every order by the two-share rule. The probing theorem covers one extended probe with XOR input sharing.

| Circuit | Width | Total gates | Registers | Register depth | Declared words |
| --- | --- | --- | --- | --- | --- |
| `oneRandRobustB2A` | 0 or 1 | 14 | 4 | 3 | 1 |
| `oneRandRobustB2A` | 2 | 22 | 7 | 3 | 1 |
| `oneRandRobustB2A` | 3 | 30 | 10 | 3 | 1 |
| `oneRandRobustB2A` | 32 | 262 | 97 | 3 | 1 |
| `robustB2A` | All | 12 | 3 | 2 | 2 |

The initial branches cost six gates including one register. Position zero contributes seven gates and three registers even when k = 0. Each further position adds eight gates including three registers. One last XOR makes the second output. Truncated subtraction gives the same counts at zero and one. `robustB2A` uses fewer gates, registers and stages at every width. `oneRandRobustB2A` uses one fewer word, saving k random bits, zero at k = 0. Register depth is the maximum number of register operations on any gate path. Physical delay and alignment of signals between cycles lie outside that measure.

`isLeast_randCount_isRobustPINI_b2a` ranges over all well-formed `RegConversion k` with exact marking `c.isReg = isRegGate c.program`, pointwise correctness and robust PINI at the selected positive order. All declared port counts and source maps are allowed. There is no `Complete` premise. For k ≥ 2 the lower bound uses recoverability of the ordinary observation from each cone, monotonicity down to one and the singleton-tape impossibility. That argument does not require completeness or the marking equality. The equality fixes which designs the minimum compares. For k ≤ 1 the direct circuit realizes zero, so the named one-word circuit is optimal for words exactly at k ≥ 2.

### Evaluation and proof status

The report's rows 323 to 335 describe kernel theorems with the scope qualifications above. Rows 336 and 337 correctly separate guards from kernel examples. A numerical check of a theorem's consequence gives evidence about execution. It adds no independent mathematical proof.

| Test | What runs |
| --- | --- |
| `Joined.lean` | Direction checks for the even cells and logarithmic A2B at width two, prefix A2B at (2,1) and BCZ at (0,2). The zero-share network uses zero words. Width-two even and logarithmic networks cost (73,6) and (178,12) for one addition and two rounds. The latter is checked for typing. Coron and BCZ with prefix output give (54,8) and (58,8) at (2,1). Direct comparisons use the program counts for n,k from 0 to 3. |
| `Direct.lean` | Both adders at (2,2), m from 0 to 3, state (1,3), keys (2,0) and rotations (1,2). The guard checks typing, both costs, five cells per round and decoded `MNet.eval`. One separate `Implements` guard checks the carry round at width one for all inputs and tapes. |
| `Costs.lean` | Reads actual program lengths and declared words. `via` sums two B circuits, n arithmetic gates and one A. The 15 general entries and nine two-share entries all have guards. No flattened circuit is evaluated there. The first guard samples 15 widths, and BCZ and Coron are compared at n = 0 through 7 at width two. The last 6 by 70 grid uses formulas only. |
| `Sums.lean` | The word counts cover k = 0 through 3 and m = 0 through 4. The decoded network checks use one vector per length at width two, m = 0 through 5. The arithmetic guard covers f,p,d below 12 and m below 20. The larger guard uses actual carry and A2B sizes with fixed B costs at k below 42 and m below 12. Both `example` proofs instantiate threshold theorems. At (3,32) they check the gate saving for one addition and the word comparison for one and two. The exact count guards are in `Costs.lean`. |
| `BitRegisters.lean` | Formula distributions and recombination at k = 0 through 4, program counts through width eight, and `Implements` and `robustOne` for the real width-three circuit. `robustOne` checks a singleton choice for each wire and the prescribed index for each output. The width-32 example applies the general theorem. It performs no exhaustive computation. |

**Review checks in `MaskingTest/Review/P3b/`.** All four modules built by name.

* `Certificates.lean` proves `verified_tapes`, `common_circuit` and the width-two identity example in the kernel.
* `Pairs.lean` proves `pair_savings` and `common_minimum` for every width. It uses finite kernel reduction below 27 for the two prefix inequalities and the general crossover above that range.
* `Costs.lean` reads the actual component circuits for all nine pairs at widths 0 through 35, 64, 65 and 66. It compares each saving, both minima, simultaneous attainment and m = 0 through 5 for sums. For n = 0 through 4 the checks cover widths 0, 1, 2, 3, 4, 5, 6, 9, 10, 17, 18, 26, 27, 32, 33, 34, 64, 65 and 66. They check both input candidates, the prefix output, carry comparisons and the lengths on either side of each strict sum threshold. These are compiled guards.
* `Registers.lean` proves the pointwise outputs, the exact cost differences and agreement of the register marks with the operation symbols for every width. Guards check every mark, the two registered inputs visible to each bit XOR, the set of result registers visible at output 0 and the two raw ports visible at output 1. They read the actual `glitchExt` at widths 0, 1, 2, 3, 4, 8 and 32. A combined check evaluating every `program.lines` entry exceeded 120 seconds. The per-line equality is now a kernel proof by `isRegGate_eq`. Direct evaluation checks the positions independently.

### Literature comparisons

These attributions use the local research notes. Their confidence labels concern the earlier search.

* **Composition and networks.** Note 03 §3.2 reports Cassiers and Standaert's PINI composition and trivial linear gadgets. Note 02 §2 lists Bronchain and Cassiers' bitsliced PINI conversions and addition. The contracts here combine verified word programs, mixed domains, a common order, costs and a single-circuit realization. I found no statement of these exact network contracts in the notes.
* **Choice of conversion and sum length.** Notes 02 §§1 and 2 and 04 §5 report Goubin's one-word first-order conversions, the parallel-prefix work of Coron, Großschädl, Tibouchi and Vadnala, the general CGV conversion, and the Coron and BCZ SNI constructions. The local logarithmic two-share circuit includes a refresh. Its four words and its threshold use this circuit's costs. Some paper conventions charge random generation as an operation. Here ports are counted separately. The arithmetic criterion for amortizing a fixed cost follows by integer division. I found no matching published thresholds for these nine choices, prefix intervals or m+1 operands in the project notes. The earlier local comparison for a Goubin addition is in `docs/reviews/P4.md`.
* **Hardware.** Note 03 §4 distinguishes glitches from transitions and records the two-stage HPC2 and one-stage HPC3 Boolean products with d(d+1)/2 and d(d+1) random bits. Note 02 §3 lists Schneider, Moradi and Güneysu's threshold adders and Bache and Güneysu's pipelined HPC2 adders. For a Kogge-Stone adder the latter entry reports d(d+1)((k−1)(log k−1)+1) random bits in its width convention. These are bit-level hardware costs. The ordinary word-network thresholds give no hardware timing result.
* **Conversions with registers.** Note 02 §3 attributes a one-cycle first-order and four-cycle second-order glitch-PINI B2A to Shahmirzadi and Hutter from an abstract. The entry gives no corresponding random-bit count. Liu et al.'s A2B is reported at 14 cycles and 1056 random bits for order two and 32 bits. The X2X entry reports 140 bits at width 13 and order one modulo 2^13, with word-level NI. Zhu et al.'s four-cycle result uses different moduli and a relaxed model. The local design uses k random bits and depth three for a two-share B2A under the specified cone semantics. I found no matching minimum over explicitly marked word circuits or the same position-wise coupling in the notes. The search in note 04 §§5 and 7 found no corresponding lower bound on conversions or register latency.

### Proof hygiene

Single-worker profiles reported cumulative type checking of 447 ms for `TwoCosts.lean`, 331 ms for `SumCosts.lean` and 20.7 ms for `BitCoupling.lean`. The only `decide +kernel` in these eight library files is the width-zero size check in `goubinA2BOneRand_size_all`. I saw no indication of a declaration near a limit in the profiles. The executable cone check above has a separate cost.

The names follow the existing conventions. The short construction helpers `Registered.BitB2A.constant`, `branches`, `position` and `step` are implementation details of the design. They could be private if the public interface retained the design and its theorems. The identity in `BitCoupling.combine` specializes `Registered.B2A.combine` with second mask zero. I checked this proof with Lean in the `Registered.BitB2A` namespace.

```lean
  have h := Registered.B2A.combine (k := k) ⟨u.x, u.y, ![u.ρ 0, 0]⟩
  change (second u ^^^ 0) ^^^ (first u ^^^ 0) = result u at h
  simpa only [xor_zero_word] using h
```

The revised first-pass comments distinguish complete coverage from declared costs, give the small-width Goubin counts and restrict the privacy claims and the A2B carry count. The surviving test wording is listed above.

## Improvements

1. Give a common comparison theorem for the attainable gate and word pairs, with witnesses. Include the simultaneous minimum through width 26 and the isolated gate saving at width nine.
2. State a reusable network realization result retaining the tape bijection, pointwise output equality and a single witness for all orders. Derive the tape cardinality directly from verified cells.
3. Extend the registered comparison to joint constraints on words, stages and registers. In particular, the one-word minimum alone leaves open the minimum depth for one word at widths above two.

## Not examined

I did not repeat the coordinator's mechanical checks, run large tape enumerations, verify external publications or assess physical glitches, transitions or clock timing. I found no discrepancy with the coordinator's stated checks.

## Not done and open points

**Not proved** here are global addition optimality, joint optimality of register depth and random words, the minimum robust A2B cost, or a realization of the registered networks preserving all extended observations. I made no change to library declarations or existing reports.

## Sources

* **V.** Local texts read in this session include `README.md`, `Masking.lean`, `docs/directions/P3.md`, `docs/reviews/P3.md`, the eight new modules and five tests listed above. The cone and realization checks also use the relevant definitions and lemmas in `Masking/Robust/Circuit.lean`, `Registers.lean`, `RegisteredB2A.lean`, `Typed.lean` and `Flat.lean`.
* **V.** Local sections read in full include `docs/research/02-conversion-algorithms.md` §§1 to 3, 7 and 8, `03-security-notions-and-composition.md` §§3.2 and 4 and `04-lower-bounds-and-complexity.md` §§5 and 7. These labels apply to the local texts.
* **D.** Review proofs, concrete cost and cone checks, boundary calculations and interpretation of the contracts.
* **M.** No additional literature claim from memory.

## How to check

Run each command separately at the repository root.

```text
timeout 90 lake build MaskingTest.Review.P3b.Certificates
timeout 120 lake build MaskingTest.Review.P3b.Pairs
timeout 100 lake build MaskingTest.Review.P3b.Costs
timeout 45 lake build MaskingTest.Review.P3b.Registers
timeout 65 lake env lean -j1 --profile Masking/Explore/PINIMixed/TwoCosts.lean
timeout 75 lake env lean -j1 --profile Masking/Explore/PINIMixed/SumCosts.lean
timeout 75 lake env lean -j1 --profile Masking/Explore/PINIMixed/BitCoupling.lean
```

## Deviations from the rules

None.
