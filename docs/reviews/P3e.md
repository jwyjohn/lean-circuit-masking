# Independent review of registered conversions with carry-save layers

## Verdict

**Accept with corrections.** I found no false main theorem or wrong
cost entry. The security proofs cover the emitted programs with their
own glitch extensions. At two shares the carry-save A2B uses ten more
gates and four more registers than the interval A2B at every width.
The depths and tape sizes agree.
The corrections concern the empty compressor, the two senders, the
scope of the lower bounds and the signals visible at an internal probe.

## Goal

Review the fifth pass through `e47eabc`, including the preceding two
commits of that pass. Locations refer to `docs/directions/P3.md`,
`Masking/Explore/PINIMixed/` and `MaskingTest/Explore/PINIMixed/`.
The independent checks are in `MaskingTest/Review/P3e/`.
The cost tuple lists gates, registers, random words and register depth.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `P3.md` 1386 and 1429, `CarrySave.lean` 85, `compress` and `two` | The declared depth is two. At zero shares the program has no gates and depth zero. The kernel example in `Costs.lean` gives the exact formula. On two zero inputs both leaf rows are entirely zero. | “The compressor preserves the decoded sum. Its emitted depth is two for positive share counts and zero for zero shares.” Use “Each two-input leaf produces two rows with one potentially nonzero position each.” |
| Wrong | `JointThree.lean` 12 to 14 and 28, `alpha` and `beta` | For x = 2, the first sender maps 0 to 0 and 2 to 6. On the upper two bits at fixed low bit zero this cannot be a translation. At y = 0 the second sender is the identity. See the kernel checks in `Scope.lean`. | “At fixed low tape bit the first sender can also negate the upper two bits. The second sender returns r for even y and 1−r for odd y, then adds y AND 2 in either case.” |
| Misleading | `P3.md` 1395, `RegisterCover.lean` 118, `cover`, and `RegisterLower.lean` 10, 69, 112, 127 and 142, `rectangle` and the three bounds | The short descriptions omit essential conditions. At one share or width at most one, `zero_both` supplies a valid complete circuit with zero registers and depth zero. At order zero see `P3d/Scope.lean`. With inconsistent marks see `P3c/Marks.lean`. The detailed report at 1557 is correct. | “With nontrivial words, matching register marks and order-one robust PINI for c.glitchExt, at most c.regCount indices determine all registers at fixed tape. If n ≥ 2 and c.regCount < n, two tapes give the rectangle at every output.” For the lower bounds use “For n,k ≥ 2, explicit matching marks, correctness on all inputs and tapes and robust PINI for c.glitchExt at t ≥ 1, either conversion needs at least n registers and depth at least one.” |
| Misleading | `PairViews.lean` 12 to 14 and 49, `see`, and `P3.md` 1611 | The label supplies enough information to simulate a cone. An internal probe can see fewer signals. In `pairTwo 1` the extension at gate 2 contains two wires including register 1. It is a strict subset of the three-wire extension at output index zero. See the compiled check in `Scope.lean`. A register probe sees only that register. | “Before registration the sender and the pair word suffice. After registration the local share and the incoming messages suffice for every probe in that row.” Describe `see` as “Additional equalities sufficient for the label.” |
| Weak | `PairStage.lean` 13, 170 and 176, `twoDepths` and `pairTwo_minima`. `P3.md` 1399 and 1599 | The construction uses m+2 shares. Omitting the class permits a zero-depth example with inconsistent marks. Both report passages give the correct order. | “At width two with m+2 shares and t ≥ 1 the minimum depth in each twoDepths set is one. The set requires well-formed outputs, matching marks, correctness and robust PINI for the circuit's glitch extension.” |
| Weak | `CarryBounds.lean` 155, `robustCsaA2B_le`. `RobustCsaB2A.lean` 126 and 163, `csaMaskDepth` and `robustCsaB2A_depth_le` | The two inequalities supply upper bounds. At n = 1 both circuits cost zero at every width. The fixed-width quadratic statements have separate proofs. | “The counts have quadratic upper bounds in n with a logarithmic factor in k.” Use “For n ≥ 2 the extra compressor and refresh add three stages. A sum of logarithmic terms bounds B2A depth for all n.” |
| Weak | `RegisterWords.lean`, `a2b_word_interval`, `b2a_word_interval`, and `P3.md` 1590 to 1591 | Both intervals are correct. At width two each upper endpoint is at least twice an attainable positive word count for every share count N ≥ 2. See `Words.lean`, `pair_words`. | Add “At k = 2 and N = n+1 ≥ 2 the same pairTwo circuit also gives the upper endpoint N*(N−1)/2 in both directions.” |
| Weak | `P3.md` 805 and 1645 to 1650, tests `BooleanTree`, `CarrySave` and `MaskCarry` | The current one-bit test uses `oneBitPINI`. The two small A2B guards instantiate local stage circuits. Mask cancellation uses the word function twice. | “BooleanTree uses oneBitPINI at (2,1). CarrySave checks the local circuits named two and three. MaskCarry checks the unshared cancellation identity with two reductions.” |
| Cosmetic | Test `Timed.lean` 10, `timing` | The header, doc comment and cumulative labels are present. The helper is still public in the root namespace. | Use `private def timing` in `namespace MaskingTest.PINIMixed.Timed`. |

### Checked and found correct

* Both conversions are single registered word circuits. The correctness
  equations, marks, PINI orders and probing orders agree with the report.
* The recurrences, all 16 strict comparisons, all 48 measured counts
  and all 16 formula depths in the wide table agree with the code.
* The width-two depth minima and the weighted width-three minimum use
  the stated resources. Neither minimum includes a gate weight.
* Both message order obstructions require the stated local decoders.
  The limits on the two literal sender formulas are correct.

### Circuits and observations

For decoded words a, b and c, `reduce` returns parity and twice the
bitwise majority, modulo the word size. The identity
`((a XOR c) AND (b XOR c)) XOR c` computes that majority with one
product. `reduce_sum` includes width zero. The parity and c have
two explicit delay stages. The product uses `Product.row` and
`Product.cross` in `WordHPC.lean`. Each row registers both diagonal
operands and the diagonal product. Each ordered off-diagonal term
registers a mask, a masked operand and the two AND results.
The final XOR and shift add no register depth.

`parts` lists left zero, right zero, left one and right one, where
zero and one are row numbers. The fourth word waits two stages as
the first three enter the first compressor. The second compressor
then takes the two results and the fourth word. Thus `four_sum` groups
positions 0 with 2 and 1 with 3. `join_sum` requires equal child
depths. `join` delays both left rows by the depth difference.
`build` stops at two or three inputs. A saturated child request in
`Stage.simulateBlock` uses the complement of the requested indices,
the identity tape permutation and reflexivity of the child views.

The A2B tree uses one final prefix addition. The B2A tree reduces a
zero and n−1 masks. The delayed Boolean input and the two mask rows
enter another compressor and one prefix addition. `MaskedSum.stage`
refreshes the sum, registers the refreshed shares, recombines by XOR
at index zero and delays the negated masks for the other outputs.

`WellFormed` requires every output to select a wire. `Complete` means
the source map is onto the declared shares and random ports.
`Stage.indexedCircuit_eq` identifies the emitted circuit with the one
in `Stage.secure`. Its marks agree with `isRegGate`. Each conversion
implements identity between the named encodings on every tuple and
tape. PINI uses `IsRobustPINI G c.glitchExt t` for every t.
The probing theorem uses n probes for n+1 uniformly shared inputs
of one word under the input encoding. A saturated request can use all
remaining shares. At order zero the only request is empty.

`RegisterCircuit.glitchExt` stops at a primary port or marked gate.
A combinational gate contributes the union of its argument extensions.
A nullary constant gate has an empty union. The optional wire
`none` has its own singleton. The depth interpretation initializes
all inputs, including every random port, at zero. Each register
operation adds one to its input depth. Other gates take the maximum
input depth. The final maximum includes unused gates. The mask
register in `Product.cross` can have depth one even when a data
register has depth d+1. This model holds data and tape stable for one
execution. It gives no throughput or transition guarantee.

### Costs and strict inequalities

Write h = `Nat.clog 2 n`, j = `max (Nat.clog 2 (k−1)) 1`,
D = 2j+2, L = `CSA.levels n` and Q = n(n−1)/2. Subtraction on
counts truncates at zero. For n ≤ 1 both emitted circuit tuples are
zero. With zero shares both decoders are zero and there are no output
positions. One share passes through. For n ≥ 2 the circuits still
emit the tree at k = 0 or 1. At k = 0 the tape has only one possible
value despite the positive number of ports. At k = 1 XOR and addition
coincide. At k = 2 the full construction also uses j = 1.

For n ≥ 2 let (g,r,w) denote just the reduction costs. They start at
(2,0,0) and (105,45,3). The latter includes the two gates of a virtual
child in `treeSum`. For n ≥ 4 the increments are two products, 24n
additional gates, 10n additional registers and both left delay lines
in the gate and register totals. The two products use 2Q words.
`levels_split` adds four to the larger child's depth.

Let H = n(5+9(n−1)) and R = n(3+4(n−1)). I get the following A2B
tuple after adding `Prefix.adder`.

* Gates are g + 2jH + (7j+4)n.
* Registers are r + 2jR + (4j+2)n.
* Random words are w + 2jQ.
* Depth is L + D.

Set M = L + D + 3. B2A adds nL + H + 10n gates for the input delay
and compressor. It also adds n + (n−1) for the zeros and mask inputs,
n² + (n−1) for the refresh and final XOR, and (n−1)(1+M) for the
negated masks. The register increment is nL + R + 4n + n + (n−1)M.
The word increment is n−1 + 2Q. Its depth is M. These agree with
all four cost conjuncts. The two depth bounds have constants 4 and
7 after the common logarithmic terms. The upper bounds on the three
counts have factors (66,32,3) and (144,79,8) multiplying
`n^2*(Nat.clog 2 k+1)`. The underlying `CSA.bounds` and `maskBounds`
give the same upper factors with j in place of the logarithm plus
one. For n ≥ 2 they also bound twice each count below by j·n².
All six fixed-width quadratic results use `IsThetaAtTop`.

The four comparisons have the following strict boundaries.

* Against `robustKsA2B` each of the first three resources improves
  exactly at n ≥ 3. Against either A2B tree, depth improves exactly
  for n ≥ 3 with k ≥ 4 or, for n ≥ 3 at narrower widths,
  n ≤ 3·2^(h−2). At k = 3 it improves for n = 3, 5 and 6 and ties
  for n = 4, 7 and 8. At k = 4 it improves for all six.
* Against `robustKsB2A` gates, registers and depth improve exactly
  at n ≥ 1 and words at n ≥ 2. Against `robustRecB2A` depth improves
  at every positive n. At n = 0 all B2A comparisons tie. At n = 1
  gates and registers also improve against the interval tree and
  words tie.
* All six triples at lines 1541 to 1546 match `separate` and
  `compare_masks`. With zero slope, `wins_iff` reduces to a < b.
  For c > 0 the inequality holds at every width if a < b or
  d = (a−b)/c is zero. Otherwise the last failing width is 2^d+1
  and the first passing width is 2^d+2. At n = 3 all three interval
  A2B comparisons start at k = 4. At n = 4 the three thresholds
  are 6, 6 and 10. All three B2A count thresholds there are 4.
  The guards in `Costs.lean` include each neighboring width for n = 4.

The report makes no unconditional claim of savings. It gives examples
at (3,2) and (8,32). The additional kernel proof `two_shares` yields
the exact differences at n = 2. The kernel example at k = 8 gives
(220,112,6,8) against (210,108,6,8).

### Register and tape bounds

`RegisterCover.step` probes the argument of a register. The
order-one simulator can request at most one share index. Every raw
share in the argument cone must belong to that set. Tape ports are
fixed. The remaining signals are outputs of earlier registers.
Induction fixes all registers from the union of the requested sets.
This leaves room for indirect dependence on many shares at a single
register. `cover` bounds the size of the union.

With fewer registers than shares choose a missing j and a different i.
The output-j coupling for changing i at j = 0 also works at j = 1.
At other outputs the change of j has no effect on each fixed tape.
`rectangle` gives two tapes shared by all coordinates, for each
commutative operation. For B2A sum the equations. For A2B take the
XOR. Both give 1+1 = 0 at width at least two, a contradiction.
For the depth bound one marked gate suffices once marks agree with
operation symbols. The proofs need neither `Complete` nor `WellFormed`.
Both carry-save families witness that the hypotheses are consistent
for every permitted n, k and t.

* The kernel proof `zero_both` uses `Box.delay` of length zero. With
  matching marks at positive order, one circuit can meet both contracts
  with zero registers and depth zero exactly for n ≤ 1 or k ≤ 1.
  At zero shares the register inequality itself is trivial.
* `weighted_zero` in the preceding review witnesses order zero with
  two shares at every width. It returns the sum or XOR and a zero
  share, with no registers. `mark_premise` in `P3c/Marks.lean` has
  two shares, width two, one mark and zero register instructions.
  Each direction works at every order in that enlarged class.
* The bound n is exact for two shares through width three starting
  at width two, and also at width four for B2A. For larger two-share
  B2A widths three registers suffice. For two-share A2B at k ≥ 4
  the available upper bound is `min (3*k) (36*j)`. At width two for
  general n the pair circuit uses n(n−1) registers, a factor n−1
  above the bound. At (4,32) the smallest register counts among
  the three compared trees are 848 and 1001 against a bound of 4.

The tape argument only needs correctness, robust PINI at t < N on
N shares, k ≥ 1 and (m+1)(N−t) ≤ N. Each stable wire is determined
by its extension. The block divisibility theorem and word rounding
give m−m/k words with integer division. No mark equation is needed
for this implication. At t = 0 only m = 0 fits. At k = 1 the lower
end is zero. For N = n+1 and t = n use m = n. `registeredWords`
requires well-formed outputs, matching marks, correctness and robust
PINI. Completeness is optional. The two upper ends use the minimum
of interval and carry-save tape counts for the respective direction.
At width two `pair_words` gives a stronger witness in both sets.
For N = 3 the pair circuit uses three words and the two tree upper
ends are eight for A2B and seventeen for B2A.

### The exchanges

In `PairViews.msg i j` the recipient comes first. Transmission
labels put the sender first. Each pair shares one word. The two
senders apply involutions. The XOR of their compositions in opposite
orders contributes exactly the shifted product of the low bits.
The high-bit correction leaves the low bits unchanged. This gives
both decoding identities for the same result vector.

`simulate` pays for the requested rows and one endpoint per internal
transmission. When the sender is already a requested row it can pay
for the other endpoint. With just one row requested on a pair, the
inverse new sender map after the old map couples the pair word.
When both rows are requested, input agreement permits the identity.
The product of the permutations respects the unordered tape slots.
The model simulation budget is `P.card + A.card < n`. The emitted
circuit theorem supplies every order.

`pairTwo m` uses n = m+2. Each ordered pair uses five gates including
one register. Reduction, the constant, the high-bit mask and the local
XOR give the stated n(6(n−1)+2) gates in total. At two shares this is
16 gates. The earlier `jointTwo` uses 15 at the same word, register
and depth costs. The kernel comparison is in `Scope.lean`.
The two `IsLeast` statements concern depth alone at t ≥ 1.

For `jointThreeB2A` both maps permute the common eight-element tape.
The two local expressions meet the B2A identity at all 512 triples.
The circuit has tuple (34,2,1,1) and matching marks. The exact minimum
in `registeredCosts` is u+2v+w for natural weights on words, registers
and depth, respectively. The proof puts this circuit in the set and
uses the three separate lower bounds for each member. This covers
zero weights. The set requires `WellFormed`, correct marks, B2A and
robust PINI at the specified positive order. The witness also has
`Complete`. The 34 gates are a construction cost.

`b2a_order` and `a2b_order` allow an arbitrary common message type T.
Both maps at input zero must fix each tape. The only decoder arguments
are `L(x,B(y,r))` and `R(y,A(x,r))`. The equations on the axes imply
that the two compositions differ whenever the input sum differs from
the XOR. No security or permutation hypothesis is needed.
`wider` instantiates the literal formulas at k ≥ 4. At x = y = 4 and
r = 0 both compositions give zero while the sum is 8 and the XOR is
zero. This excludes both identities for those senders and views.
Other senders and other views remain outside the conclusion.

### Evaluations and proof hygiene

I ran each of the twelve original tests separately with a 60 second
limit. All passed. Times include startup and are rounded to tenths
of a second. The checks in this table are compiled evaluations.

| Test | Seconds | What the test covers |
| --- | --- | --- |
| `CarrySave` | 10.0 | All four-bit triples. Local A2B at (2,2) on every input and tape with `robustOne`. At (3,2) one tape per input. |
| `CsaCounts` | 10.8 | Counts through nine shares at width four. Real depths through four shares at width two. Six width-five samples and eight wide tuples. |
| `MaskCarry` | 1.6 | All three-bit input and mask triples. Four comparisons for 2 through 17 shares at widths 0 through 31. |
| `CsaMasks` | 9.6 | Counts through eight shares at width four. Real depths through three shares at width two. Seven width-five samples and eight wide tuples. |
| `CsaComparisons` | 2.1 | Formula comparisons over 24 share counts and the 13 widths at lines 1653 to 1654. Both (3,2) tuples. |
| `RegisterCandidates` | 15.3 | Three candidate register bounds on six families and `jointTwo`. The word inequality on the six families. Both single-share examples. |
| `PairMessages` | 16.5 | Map identities, `robustOne` on two shares and both decodings for all 64 inputs and 64 tapes on three shares. |
| `ThreeMessages` | 5.4 | Both formulas, injectivity, decoding, actual implementation, costs and eight collision widths. The coordinator checked `robustOne` separately. |
| `OneBit` | 3.7 | Both one-bit representation identities and the shared evaluation function. |
| `RobustRecB2A` | 4.9 | Order one at (2,1), implementation, counts through four shares, depths through two, strict comparisons and a (3,4) sample. |
| `BooleanTree` | 5.2 | The corresponding full tree checks with the same depth range and sample. |
| `Timed` | 4.5 | Cumulative measurements at (3,32), (4,32), (5,32) and (6,2). |

The wide queries read the three counts from real programs and use
formulas for depth. The guards compare small cases. The one-bit
table compares sorted observation distributions for every input and
tape. It includes `extNone` and checks the output at each index against
that index's input mask. In the three new review modules, `#guard`
denotes compiled evaluations. All `example` and `theorem` declarations
are kernel checks. The depth guards cover n = 0, 1, 2 at k = 0, 1, 2, 3
on both emitted programs and the compressor.

With one Lean thread and profiling, `JointThree`, `PairViews`,
`CarryComparison`, `CarryMaskBounds` and `RegisterLower` each finished
within seven seconds. A reported `decide` in `JointThree` took about
0.49 seconds. I found no decision close to a time limit.
The naming follows the surrounding files. `CSA.shortCount` repeats
`Interval.short`. The end of `one_le_depth_of_isRobustPINI` repeats
the gate argument of `one_le_latency_of_regCount` at arbitrary n.
The weighted proof in `JointThree` repeats the two-bit argument in
`JointMin`. A shared lemma with width as a parameter would cover both.
`Three.matchL` and `Three.matchR` have only local uses here.

The seven earlier library edits change comments. `AddressBound` and
`MessageBound` now specify the decoder arguments. `FourMessage` and
`JointMin` identify the class, order and resources. `RobustRecB2A`
separates the empty depth. `StageFacts` limits the empty case to a
stage. `DisjointMerge` identifies the share index. The earlier report
now states the growth domains, zero denominators, merge hypotheses,
mask simulation budget, stable timing and exact sample checks.
The earlier theorem statements remain unchanged. The cosmetic proof
reuse points in `MaskDirect` and `PrefixCosts` remain. The two older
matching lemmas still have local uses. `Joint.inputs` now also serves
`JointThree`. Both earlier slow tests completed in the current run.

## Improvements

1. Compare the three-share, 32-bit A2B with Liu et al. at the
   register level. Account for data arrival, tape arrival and the
   registers needed for consecutive executions. This would clarify
   the identical depth and randomness numbers.
2. Determine how many registers a depth-one conversion needs at
   width two. The lower bound counts distinct input indices.
   The pair construction pays for both directions of each pair.
   At three shares this leaves the interval from three to six.
3. Include `pairTwo` in both width-two word intervals. Report gates
   alongside the word, depth and register minima. The 15-gate and
   16-gate witnesses already separate these objectives.

## Not examined

I used the coordinator's mechanical checks as supplied. I did not
repeat the full build, library audit, comparison of earlier declarations
or search for forbidden constructs. I did not profile every helper,
evaluate the depth of any large program, open external papers, or
examine physical implementations. This review concerns the fifth
pass at the stated revision.

## Not done and open points

* **Not proved.** Stronger universal register bounds such as 2(n−1)
  or n(n−1)/2 for n,k ≥ 2, positive order and correct marks.
  The candidate tests cover only the named families.
* **Not proved here.** Depth minima above width two for three or more
  shares, or simultaneous word and depth minima at every width.
* **Not proved.** Exact general gate or register minima for either
  conversion. The sender collision alone imposes no such lower bound.

## Sources

* **V.** The local README, research README, fifth pass of
  `docs/directions/P3.md`, the sixteen new library modules and the
  twelve tests named above. I also read the changed comments, the
  relevant definitions in `Masking/Robust/Circuit.lean` and
  `Masking/Complexity/Measures.lean`, the preceding review findings,
  and the cited local research passages. Only the local texts have
  this label. The notes use their own evidence grades for the papers.
* **M.** Wallace and Dadda trees are precedents for reducing many
  unmasked operands to two rows before a final addition.
* **D.** The independent cost, scope and tape checks and the
  comparisons below use the local statements and the research notes.

### Literature comparisons

* **D.** Note 02 §3 records threshold adders of Schneider, Moradi
  and Güneysu at orders one and two, and the pipelined HPC2
  Kogge–Stone, Sklansky and Brent–Kung adders of Bache and Güneysu.
  Note 03 §4 gives latency two for HPC1 and HPC2. HPC2 uses
  d(d+1)/2 random bits at order d per bit product. HPC3 takes one
  cycle and twice the randomness. Note 01 describes the FreeHold
  proof for compiled Boolean circuits with glitches. These precedents
  cover the masked products and prefix design. I found no matching
  statement in the notes of the two interval reductions with these
  delay counts, the strict comparison thresholds or their Lean proofs.
* **D.** Note 02 §3 gives the closest numerical comparison. For
  second-order 32-bit A2B, Liu et al. report 14 cycles and 1056
  random bits through the X2X comparison. With three shares this
  circuit has depth 14 and 33 words, also 1056 bits. The interval
  tree has depth 24 and 40 words. Equal numbers alone establish
  neither design identity nor a common clock schedule.
* **D.** The same note lists Shahmirzadi and Hutter's adder-free
  B2A at one and four cycles at orders one and two. The 32-bit
  carry-save B2A has depths 15 and 17 respectively. The new
  three-bit witness has depth one and attains three minima together.
  Fritzmann et al. cover first-order conversion accelerators.
  Norga et al.'s X2X combines directions with DOM and word-level
  NI. The width-two circuit here meets both equations in the same
  program at every share count from two, with robust PINI. Assael
  and Elbaz-Vincent treat modular addition and subtraction with
  glitches and transitions. Zhu et al. report four cycles per
  direction for specific moduli in a relaxed robust model.
* **D.** Notes 04 §§5 to 7 and 03 §4 distinguish multiplicative
  depth, register depth and clock cycles. Moos et al. give a
  two-cycle multiplication with (d+1)²+(d+1) registers and leave
  the smaller-register question open. Gross, Iusupov and Bloem
  study low latency without share compression. The HPC result on
  one-cycle refresh charges at most d extra registers. Note 04 also
  records one-cycle designs by Müller, Lammers and Moradi and by
  Zhang, Nikova and Nikov. The search of this project found no
  earlier general register or latency lower bound for masked gadgets.
  The nearest local results are the two-share register and latency
  bounds. The new cover and rectangle arguments allow arbitrary
  share counts. I found no matching pair-exchange minimum, weighted
  three-bit optimum or normalized message obstruction in the notes.
  The tape lower bound applies the earlier local block divisibility
  and word rounding results through stable observation.

## How to check

Run each command separately.

```text
timeout 60 lake build MaskingTest.Review.P3e.Costs
timeout 60 lake build MaskingTest.Review.P3e.Scope
timeout 60 lake build MaskingTest.Review.P3e.Words
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/CarrySave.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/CsaCounts.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/MaskCarry.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/CsaMasks.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/CsaComparisons.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/RegisterCandidates.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/PairMessages.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/ThreeMessages.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/OneBit.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/RobustRecB2A.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/BooleanTree.lean
timeout 60 lake env lean MaskingTest/Explore/PINIMixed/Timed.lean
```

## Deviations from the rules

None.
