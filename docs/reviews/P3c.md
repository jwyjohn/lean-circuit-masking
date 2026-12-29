# Independent review of the registered word circuits

## Verdict

**Accept with corrections.** The four main programs have the claimed correctness, robust PINI, probing privacy and costs under their Lean hypotheses. The two-share minima use the intended explicit register model. The mark equation matters in both directions, as the kernel examples at width two show. The report needs the precise stage and coupling hypotheses. The checks found no incorrect numerical entry.

## Goal

Review the third pass of `docs/directions/P3.md` at `e47902f`. Library filenames below are relative to `Masking/Explore/PINIMixed/`. Original tests are in `MaskingTest/Explore/PINIMixed/`. Review tests are in `MaskingTest/Review/P3c/`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed replacement text |
| --- | --- | --- | --- |
| Misleading | `P3.md` 568 and `Stage.lean` 12 to 14, `Model.Build`, `Stage.cost`, `Stage.secure` | The depth inequality belongs to the builder. An empty output type permits an empty program with declared depth one. The first example in the review test `Stage.lean` proves this. | “Build accepts data at depth d and tape words at depth zero given the pin and safety certificates and d + M.d ≤ C.limit. For the circuit built at zero, valid and output are unconditional. Security assumes a finite output type. The cost theorem assumes a nonempty output type and n = 0 → F.g = 0.” |
| Misleading | `P3.md` 684 to 693, `MaskedSum.lean` 149 to 164, `simulate` | The strict bound on the union uses `P.card + A.card < n` for n shares. For n = t = 2, P empty and A full, the union already has two elements. | “For a request with fewer than n internal probes and output indices in total, the union leaves a free index. Once the request reaches n, IsRobustPINI.all_orders supplies the complement of A and uses all inputs.” |
| Misleading | `RegisteredRefresh.lean` 12 to 15, `Recombine.couple`, `P3.md` 574 | Equal XORs alone do not give this conclusion. For width one, x = (0,0), y = (1,1) and S = {0}, keeping the incident mask fixes the difference in row 0. The second example in the review test `Stage.lean` excludes even one pair of matching tapes. | “Assume S.card < n and agreement of the two input vectors on S. A permutation fixes all masks incident to S. When a full match is requested, assume equal XOR totals and match the entire refreshed vector.” |
| Misleading | `TwoRegisters.lean` 10 to 16, `localReg`, `rectangle`, both register bounds | The primary inputs of a gate may include both shares. Locality uses robust simulation of the input to a separate register. `mark_premise` gives a counterexample to dropping the marking condition. Direct wiring suffices at width one. | “Correct two-share conversions at width k ≥ 2 with robust PINI at t ≥ 1 and marks matching the explicit register operations need at least two registers. With a sole register, the simulation of its input cone restricts the primary share inputs there to at most one index.” |
| Misleading | `TableRandom.lean` 44, `rowMatch`, and `TableDepth.lean` 74 to 76, `Pair.matchBus` | Each conclusion is `Registered.Matches … 0`. A constant observation also satisfies such a coupling. Uniformity follows separately from the permutation of the mask or the tuple injectivity in the proof. | “When the first input shares agree, a tape permutation matches the selector and this masked candidate.” For the bus use “When the first input shares agree, a tape permutation matches the address and all table entries together.” |
| Weak | `P3.md` 577 to 578, 729 to 765, table witnesses | The short results table omits their exponential sizes. The minima section gives N = 2^k and the exact counts. | “For k ≥ 2 the one-word witness uses 14·2^k + 2 gates. The depth-one table witnesses each use 23·2^k gates. These minima are separate.” |
| Weak | `Pipeline.lean` 105 to 120, `Lift` and `Step` | The structure records transport of pins. Only the concrete gate construction proves preservation via the old wire embedded in the new program. `keep` has no field for literal prefix equality. | “A block with a result, transport of every previous pin certificate and exact increments for gates and registers.” |
| Weak | `WordCoupling.lean` 116, `Product.pack` | The private cardinality proof duplicates existing bit packing. The replacement elaborated locally with the indicated import. | Add `import Batteries.Data.BitVec.Lemmas` for the private proof and use `exact ⟨BitVec.ofFnLE f, fun j => by simp [j.isLt]⟩`. |
| Cosmetic | `TableSelect.lean` 88 to 89, `unary`, and `TableRandom.lean` 12 to 14, `candidate` | `Un` also includes complement. A selected masked sum of zero makes every row zero. | “Each unary operation preserves the incoming cone.” “Only the selected row can be nonzero.” |

### Checked and found correct

* `Stage.circuit` uses `stdSrc` and `MaskedCircuit.withRegs`. Every mark equals the test for `RegOp.reg` by definition. All declared ports and selected outputs exist.
* The four `_implements` and `_isRobustPINI` families use the same concrete programs, `regInterp (wordInterp k)` and each program's own `glitchExt`. All four privacy theorems use m + 1 shares at order m.
* The cost formulas, all strict comparison boundaries, the two-share minima and the reported test ranges agree with the declarations. I found no discrepancy with the coordinator's observations.

### Compiler and simulation

`Context` assigns values to ports for a run and a relation on two runs to each label. `Safe` means that some label implies the required relation. A `Pin` certifies a stable word, its exact depth and a sufficient condition for equality throughout its actual cone. `Block.cover` includes every primary input and gate. `Pipeline.reg` starts a singleton cone and leaves its input available as a distinct probe. An unmarked operation takes the union of its argument cones. The default position observes just the default value.

`Model.Build` accepts arbitrary surrounding blocks satisfying its premises. It returns data pins at d + M.d. At the top level each data index has its own input label. A raw tape position also has a label by `Model.raw`. `Stage.secure` maps probes to labels, includes input labels in the requested indices and uses one permutation for the remaining labels and all requested output cones. The budget counts probes and requested indices before extension. A label is a sufficient condition for equality. It need not be a wire or the exact set of observations.

`Stage.joint_sim` requires index-local feeding. It proves simulation of the model's labels. An arbitrary result function in `joint` has no circuit guarantee from this theorem alone. `seq` and `fork` supply the builders. Both split the tape by `Fin.appendEquiv`. The second permutation can depend on the first block. The serial depth adds. Parallel branches share the data and select outputs at equal depth. `Box.seq` uses a decoded operation for its second stage. `Box.pair` returns both words.

`Product.simulate` obtains one index request from `HPC2.exists_shift` before choosing any bit shifts. Packing these shifts gives a word permutation. `parts` matches both product registers separately. For B2A the first tape block supplies n − 1 masks. The core adds their sum to the input XOR. When index zero is needed, a free mask makes the two totals agree. The inner simulation matches the requested rows. The refresh can then match every stored word while keeping the incident masks of those rows. The negated masks cancel in the arithmetic decoder.

At zero shares there is one empty tuple and the decoders return zero. All four functions preserve that value. No arbitrary positive-width secret is represented there. The review theorem `empty_stage` shows that a gate or tape input would have to supply an index in `Fin 0`. Thus `stage_cost` removes the zero-size premise for any stage. At one share, every nonempty request can use the entire input and the privacy order is zero. At width zero every word is equal. At width one the two decoders agree. At order zero the empty observation suffices. For positive share counts, probing privacy samples independent uniform input fibres and a separate uniform tape. The input encoding is additive for A2B and XOR for the other three programs. Arbitrary-order PINI gives no arbitrary-order probing claim.

### Register costs and timing

`depth regCost` takes the maximum number of explicit register operations on a path to **any** gate, including unused ones. A data output witnesses the upper bound in `Stage.cost` for positive n and inhabited O. The report states the timing limit clearly at lines 637 to 652, 764 to 765 and 831 to 835. A mask can feed its own register at depth one and a data XOR at depth d. The data register then has depth d + 1. One execution keeps the same tape value available throughout. A stream of inputs needs a separate schedule for mask delivery, storage, port timing and transitions. The depth theorem gives no clock period or throughput.

Write j = max(1, ⌈log₂(k − 1)⌉) using `Nat.clog` and natural subtraction, h = `Nat.clog 2 n` and Q = n(n − 1)/2. Each product row uses five gates and three registers plus nine gates and four registers per other column. These gate counts include registers. The adder uses 1 + 2(j − 1) + 1 products. The remaining operations add (7j + 4)n gates including (4j + 2)n registers. This gives 2jQ words and D = 2j + 2 stages when n is positive. At k ≤ 1 the prefix program still uses j = 1.

The A2B tree uses n(n − 1) leaf gates, n − 1 additions and (2^h − n)nD delay registers. B2A adds n local zeros, n − 1 mask bindings, nhD input registers, one addition, n² refresh gates including n registers, n − 1 fold gates, and n − 1 negations each followed by hD + D + 1 registers. Its extra tape has n − 1 arithmetic masks, 2jQ addition words and Q refresh words. All costs vanish for zero shares. The unadjusted `addDepth` and `maskDepth` parameters still have positive values there.

For n,k ≥ 2 the extra combinational count over `compactAdd` is j(3n² − n) and the saving is jQ words. Otherwise the compact counts are (n,0). The registered network comparison uses a serial budget with the two input conversions in parallel. It makes no claim of a circuit realization of that network.

### The minima and the rectangle

`registeredCosts` requires valid outputs, equality of the entire marking functions, pointwise implementation and robust PINI. Both random-word sets spell out the same requirements. A marked combinational gate and an unmarked register are both excluded. The sets allow omitted or repeated sources. The attaining designs have complete layouts by `Registered.Design.complete`. Each `IsLeast` minimizes a single coordinate.

For k ≥ 2 and t ≥ 1, zero registers contradict the earlier locality bound. With one explicit register, dependency order excludes it from its own input cone. Order-one simulation and `Simulatable.mem_of_input` put all raw shares there at a common index i. At a fixed tape the register is independent of the other share j. Match the entire output cone at j for i changing from 0 to 1 with j fixed at 0. The same two tapes still match that output when j becomes 1. Output i is unchanged by this second change on each tape. `rectangle` combines the four values per coordinate. Decoding by XOR for A2B or addition for B2A forces 1 + 1 = 0, impossible at these widths.

The bound needs neither `WellFormed` nor `Complete`. Order one suffices by monotonicity. Removing correctness allows direct wiring. Removing the security condition or allowing order zero permits an ordinary sum or XOR with a zero second output. At k ≤ 1 direct wiring is correct and secure. It suffices for the locality proof that every marked operation is an explicit register. The reverse inclusion is part of the intended class. With one mark, `localReg` uses the mark equation only to get the stable input of that marked gate.

The kernel theorem `mark_premise` checks the need for this distinction. At k = 2 both programs have complete inputs x,y,r, four ordinary binary operations, one mark on the first output and no register operation. The two output pairs are

* A2B, `((x XOR r) + y, y XOR (y + r))`.
* B2A, `((x + r) XOR y, y − (y XOR r))`.

The marked output permutes r for fixed x,y. Every other cone uses at most one input index and the tape. The theorem proves both implementations and robust PINI at every order for these marks. Neither program belongs to `registeredCosts`.

The one-word A2B table registers the selector and each candidate, then each selected row and the delayed pad. The single-stage tables register the address and each padded value. Their local pad output has depth zero. The two-register designs exchange one masked message each and use two random words. They attain the count and depth minima at widths two and three. The two width-four examples concern only the given formulas.

### Evaluations and proof hygiene

The original six test files check the instances at lines 785 to 803 of the report. `robustOne` compares multisets at a fixed share against the zero partner, trying both singleton indices for internal probes and the required index for outputs. It is a compiled check. The two width-four examples use the kernel. The `#guard` tests of word formulas alone do not exercise a circuit.

The new `Costs.lean` reads real circuit counts in 13 cases. These include (gates, registers, words) = (4320,2064,180) and (5992,2963,249) at four shares and width 32. It checks the compact comparison on 28 real pairs. For the two comparison rows it uses the prefix cost functions, actual earlier gate, register and word counts, and the earlier depth formulas. The 33 widths include both sides of every boundary. In gate, register, word and depth order, the strict savings are

* Addition, 30 through 33 or at least 37, at least 84, at most 9, at least 2.
* A2B, 33 or at least 39, at least 86, 2 through 3, at least 3.

These guards are evaluations. `Marks.lean` also evaluates both circuits before the separate proof. The other review results are kernel proofs.

With one worker the two slow `decide` calls in `RegisterMin.lean` took 1.48 and 1.61 seconds. Each identity covers 256 tuples at width two and 4096 at width three. Cumulative type checking took 3.55 seconds there and 363 ms in `RegisteredCosts.lean`. These times show no timeout. They do not measure remaining heartbeats. Names follow the local conventions. `Exchange.leftMatch`, `Exchange.rightMatch`, `rowMatch` and `selectedMatch` have local uses only. They could be private with the designs and their public theorems retained.

### Literature

These attributions describe the local notes. Their original evidence labels apply to the papers.

* Note 03 §§3.2 and 4 records Cassiers and Standaert on PINI composition and the glitch composition rule with clean input interfaces. Note 01 §2.2 reports a Rocq compiler for Boolean circuits with glitches in FreeHold. Here explicit pins transport incoming cones, and the compiler produces word programs with exact costs. The local bit-level predecessor is `HPC2.exists_shift` with `hpc2Shares_isRobustPINI`.
* Notes 03 §4 and 04 §1.3 cover Cassiers, Grégoire, Levi and Standaert's HPC1 and HPC2 and Knichel and Moradi's HPC3. At order d, HPC1 refreshes an input before DOM. HPC1 and HPC2 have latency two. HPC2 uses d(d+1)/2 random bits. HPC3 uses d(d+1) and latency one. Here one word packs k bit products with a common index request. The row adds one balancing register to the local bit design.
* Note 02 §3 lists Schneider, Moradi and Güneysu's threshold adders and Bache and Güneysu's pipelined HPC2 Kogge-Stone, Sklansky and Brent-Kung designs. The note quotes d(d+1)((k−1)(log₂ k−1)+1) bits for their Kogge-Stone design. It gives no exact cycle count for these adders. A two-stage product at each of one initial and m successive dependent layers gives 2(m+1) register stages by calculation (D). This program uses m = j and full words at every layer. Its exact thresholds concern the two named local alternatives.
* Note 02 §3 reports Liu et al.'s HPC A2B at order two and width 32 with 14 cycles and 1056 bits. The local three-share A2B has depth 24 and uses 60 words or 1920 bits (D). Shahmirzadi and Hutter report glitch-PINI B2A with one cycle at order one and four at order two, from an abstract. Norga et al.'s X2X uses word NI. Assael and Elbaz-Vincent cover first-order modular addition and subtraction. Zhu et al. use a relaxed robust model. These precedents use different circuit or timing contracts.
* Goubin's one-word conversions and the table work of Coron and Tchulkine in notes 02 §2 and 04 §5 concern other probing or cost models. The search of this project found no earlier matching proof of these word-program costs, two-share minima or the rectangle bound in notes 04 §§5 and 7. A one-cycle construction alone gives no minimum in this class.

## Improvements

1. Prove joint minima for random words, register count and depth, including the cost of realizing depth one with a bounded number of gates.
2. Give the data and mask inputs a clocked schedule and count storage for repeated executions. Relate each schedule to the existing cone semantics.
3. Expose a stage cost theorem with the automatic zero-share premise discharged and a separate upper bound for empty output families.

## Not examined

I did not repeat the coordinator's full build, trust audit or preservation checks. I did not rerun every earlier enumeration, verify primary publications or evaluate a physical implementation.

## Not done and open points

Exact explicit register minima for k ≥ 4 and simultaneous word and latency minima at every width are **not proved** in this pass. I did not examine subsequent constructions. No library file or existing review changed.

## Sources

* **V.** Local `README.md`, `Masking.lean`, `docs/research/README.md`, the third pass and closing sections of `docs/directions/P3.md`, the 21 named modules and six tests. The compiler comparison also uses the definitions in `Masking/Robust/Notions.lean`, `Circuit.lean`, `Relations.lean` and `Masking/Complexity/Measures.lean`.
* **V.** Local research note 01 §2.2, note 02 §3, note 03 §3.2 and its glitch and gadget entries in §4, note 04 §§5 and 7. Other references above are to individual local entries. No external paper was opened.
* **D.** Review theorems, examples, circuit evaluations and timing and cost calculations.
* **M.** No additional claim from memory.

## How to check

Run each command separately.

```text
timeout 150 lake build MaskingTest.Review.P3c.Costs
timeout 100 lake build MaskingTest.Review.P3c.Marks
timeout 60 lake build MaskingTest.Review.P3c.Stage
timeout 90 lake env lean -j1 --profile Masking/Explore/PINIMixed/RegisterMin.lean
timeout 70 lake env lean -j1 --profile Masking/Explore/PINIMixed/RegisteredCosts.lean
```

## Deviations from the rules

None.
