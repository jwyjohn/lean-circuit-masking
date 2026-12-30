# Independent review of modular decoding and conversion

## Verdict

**Accept with corrections.** The decoder, tape bounds and two-share
conversion meet their Lean contracts. I found no false main theorem or
incorrect measured cost. The distinction between two table translations
changes the gate comparison at width two. The report also needs the
canonical-input premise for the arithmetic round trip. Several comments
omit domains or describe a different bit operation.

## Goal

Review the fourth pass through `387a35a`, including the two preceding
commits of that pass. Locations refer to `docs/directions/P5.md`,
`Masking/Explore/PINIModQ/` and `MaskingTest/Explore/PINIModQ/`.
The independent checks are in `MaskingTest/Review/P5d/`. Write
`M = 2^k`, `H = 2^(k-1)`, `J = ksRounds k`, `P = n*(n-1)/2`.
All counts use natural subtraction.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Wrong | `Threshold.lean` 42, `decodeBit_eq` | The comment counts two transitions for every modulus. The canonical lists at 1, 2 and 3 are `[0]`, `[0,1]` and `[0,1,1]`. In all three cases the upper endpoint lies outside the list. See `Decoder.lean`. | “For x below q the rounded bit equals one exactly in the half-open interval [lo q, hi q).” |
| Wrong | `FullRails.lean` 42, `Rail.adjust`. `RailMux.lean` 76, `Rail.payload` | `adjust` maps both `1#2` and `2#2` to `1#2`. A swap would be injective. At width 2, modulus 3, input (2,0), `payload` is 2 and its low part is 0. See `Tapes.lean` and `Scope.lean`. | “XOR the word with its broadcast high bit. This clears the high bit.” For `payload` use “The conditional subtraction before masking and clearing the high bit.” |
| Misleading | `P5.md` 892 and 1179 to 1180, `minRandA2BQ` and `smallA2BQ_vs_minRandA2BQ` | `Stable.lean` replaces each register by a zero shift. `PINIConv.eraseRegisters` removes those gates. At width 2 and q in {3,4}, the table has 206 gates including 11 registers. The kernel proof `table_cost` gives a complete correct erased circuit with 195 gates, one word and PINI at every order. The linear witness uses 202 gates. The named strict comparison is correct. | “The comparison uses minRandA2BQ. Its stable translation keeps a zero shift for each register. At k = 2 and q = 3 the counts are 202 for smallA2BQ, 206 for minRandA2BQ and 195 for eraseRegisters applied to oneRandRobustA2BQ.” |
| Misleading | `P5.md` 1236 to 1238, `RoundTrips.arithmetic` | Both revised Lean comments give the premise. The recap omits it. The kernel example in `Scope.lean` satisfies all five fields with one share, k = 2 and q = 3. It fixes 0, 1 and 2 and maps 3 to 1. This changes the decoded word even with q ≤ M. | “On canonical inputs the arithmetic round trip returns canonical shares with the same decoded word. For q ≤ M their sums agree modulo q.” |
| Misleading | `BitProgram.lean` 51 to 63 and `RegisteredBit.lean` 70 to 75, comparison and decoding constructors | At k = 3, c = 1 and input XOR 5 the biased sum wraps to zero. At k = 3 and q = 5 two zero shares give bit 1 on every tape. The value theorems state the required domains. | “For positive n and k and c ≤ H the comparison is correct exactly for input XOR x < H+c.” For `intervalQ` use “Test a canonical Boolean residue with 2*q ≤ M.” For both decoders use “For 0 < q, 2*q ≤ M and all shares below q, return the rounded bit of the sum modulo q.” |
| Misleading | `Order.lean` 127, `two_pow_dvd_card_of_isNI_a2bQ` | The comment omits correctness. A constant gadget on two two-bit shares with a singleton tape has NI at order one for q = 3. Its tape has odd size. The constant example in `P5c/Scope.lean` checks NI. The report introduces correctness at line 1098. | “For n+1 shares, 0 < q ≤ M and q ∤ M, CorrectA2BQ and order-t NI imply that 2^(min t n) divides the finite tape size.” |
| Misleading | `Reduction.lean` 136, `prefix_const_transfer`, and `P5.md` 1024 | The transfer conclusion quantifies over probes in the new region with `P.card + O.card < n`. At n = 0 a nonzero public summand cannot be represented by an empty result. | “With a known zero, known operands and sufficient tape, the sum adds the public word for positive n. For probes P in this region and P.card + O.card < n, request O and at most P.card further input indices.” |
| Misleading | `Linear.lean` 74, `Pair.sni`, `FullChoice.lean` 12 to 14 and `P5.md` 1182 to 1188 | `Pair.raw` fixes the output XOR. At k = q = 3 the two outputs coincide on (0,0). Only individual outputs have the stated simulation. At k = 3, q = 5 the raw pair (7,3) has opposite high bits and difference 5 outside the signed range. Direct wiring at k = 1, q = 2 fails 1-SNI in the compiled check. | “Each output alone is simulatable without input shares.” Introduce the shared calls with “For 2 < q ≤ M”. Introduce the sign argument with “For canonical pairs and M < 2*q ≤ 2*M”. |
| Weak | `P5.md` 1057 and `RegisteredBit.lean` 47, `RegBit.window` | Positive n incurs the extra `2*J+2` stages. At zero shares `robustDecodeQ_cost` gives zero emitted depth. | “For positive n the final stage adds the depth of one prefix adder. Empty decoders have depth zero.” |
| Weak | `BlockLaw.lean` 113, `shifts`, and `P5.md` 1126 to 1133 | The theorem exposes an existential statistic. Its type leaves the choice of blocks and the connection to the output implicit. The proof supplies both. | “The proof constructs the statistic from the low d bits of block XORs at zero input. The theorem exports existence of a statistic with the stated translations.” |
| Weak | `P5.md` 1223, `OrderMath.lean` 18 to 20 | The guard accepts q = 2 by a disjunction. The closure has size one, so the divisibility test fails already at t = 1 there. | “Check closure sizes for q from 2 through 17. Check divisibility of their powers for q from 3 through 17 and t from 0 through 4.” |
| Cosmetic | `RailProgram.lean` 67, `Step.keep` | The field transports each certified value. Its type permits another wire with that value. `gate` actually embeds the previous wires. | “A pin for each previously certified value in the extended program.” |

### Checked and found correct

* The threshold formulas, the tie convention and both exact comparator
  domains agree with the statements. Both decoders use the balanced tree.
* The simulation proofs, tape exponents and the interval for three trits
  use the claimed security notions. The ordinary one-word result makes
  no claim about glitches.
* Every reported count agrees with the program or the indicated cost
  theorem. The earlier substantive comment corrections are present.

### Values and domains

For positive q, adding `q/2` before integer division rounds `2*x/q`
to the nearest integer with ties up. For odd q there is no tie.
Among even moduli the ties occur exactly for multiples of four.
At q/4 the result is one and at 3q/4 it is zero. The integer endpoints
are the two ceilings. At q = 3329 the accepted residues are 833 through
2496 inclusive. Rotation moves the accepted interval to the high end
of the residue range. At q = 1 the interval is empty. At q = 0 natural
division gives zero in Lean and the premise `x < q` is impossible.

At positive n and k with c ≤ H, the comparator returns one on
`[c,H+c)` and zero elsewhere. For c = H this covers the high half
without wrap. For c > H the natural bias truncates to zero, so the
operation reads the high bit. For example at k = 3, c = 5 and x = 4 it
returns one. Empty outputs and zero-width words decode to zero.

The kernel proof `interval_domain` gives the exact condition for
`intervalWord` on every canonical word when k > 0 and q ≤ M. It is
`3*q ≤ 2*M`. This keeps both biases in range and prevents either sum
from wrapping on canonical inputs. Otherwise x = H is canonical and
both tests return one there, while the desired bit is one. A singleton
tree returns its input. Thus at k = 3, q = 5 the singleton decoder
works for all canonical inputs even though the spare-bit condition fails.

The kernel proof `decoder_values` identifies both output XORs with
`intervalWord q (treeValue q (List.ofFn (x 0)))` for all positive n,
all k and q, arbitrary word inputs and independent tapes. Two further
kernel examples isolate the hypotheses of both correctness theorems.

* At n = 2, k = 3, q = 5, the all-zero input gives tree value 3.
  The returned bit is 1 and the desired bit is 0. Even at q = M the
  interval stage can fail, as x = H shows on a singleton.
* At n = 1, k = 3, q = 3, input 4 gives 0. Its residue 1 rounds to 1.
  At positive n a canonical tuple implies q > 0. At zero shares the
  empty tuple gives zero, including q = 0. Removing positivity alone
  admits no wrong output under the remaining premises.

### Probes and costs

`windowM` uses the advancing allocation counter for two sums.
`BitTransfer.window` passes the same requested indices to both sums.
The final row refresh discharges output requests. For the ordinary
comparator, interval and decoder, SNI holds at n−1 on unrestricted
words. The comparator and decoder also export PINI at each order.
The registered cases use `Stage.secure` and `Stage.indexedCircuit_eq`
with their own `RegisterCircuit.glitchExt` and the program's actual
register tags. Both circuits in each model have valid outputs and
complete ports. All-order PINI has content up to n−1. A saturated
request can use all remaining indices. At one share the privacy
order is zero. At width zero there is only one word.

The comparator probing theorems use uniform Boolean sharings.
`IsResidueProbingSecure` and `RobustCanonicalProbing` compare uniform
canonical input fibres and independent tapes at order n for n+1 shares.
They require `0 < q ≤ M`. They still apply without the spare bit.
At q = 1 all canonical shares are zero. The registered experiment
observes the union of the selected extensions.

The gate expressions in lines 1062 to 1073 expand from `prefixGates`,
`Prefix.addGates` and `Prefix.addRegs`. At zero shares the standalone
ordinary comparison and interval still emit two and three constants.
Both decoders and the registered comparator then have zero cost.
At positive n the registered depths are `2*J+2` and
`Nat.clog 2 n * (4*J+6) + 2*J+2`. The upper bounds on gates and words
are 57 and 11 times `n^2*(Nat.clog 2 k+1)`. The registered bounds on
gates, registers and words use 156, 80 and 7.

Two standalone comparisons exceed the interval cost by
`n*(n-1)+1` gates and P words. The ordinary rotation budget charges
`addQ` and one comparison. The direct test always saves gates and
never uses more words. It saves words exactly for n ≥ 2. The registered
comparison of total budgets charges the tree and just `robustAddQ`.
For positive n the direct decoder saves gates, registers and depth
and saves exactly P words, zero at one share. These are cost identities
even outside the value domains. The measured rows at two, three and
four shares agree with the stated counts. The eight-share row and
large depths use formulas.

### Tape bounds and the two-share program

`two_pow_dvd_of_marginals` uses a common finite sample space, equal
restricted word laws through t coordinates and a fixed bit with opposite
XORs on every sample. Expanding the signs cancels small subsets.
The two sums differ by twice the sample size. On a nonempty space
the premises exclude t ≥ the coordinate count and a bit outside the
word. On an empty space divisibility of zero holds.

`CorrectA2BQ` quantifies over each canonical tuple and tape. It imposes
no equation on other inputs. With n+1 shares, `0 < q ≤ M` and `q ∤ M`
supply a nontrivial odd divisor. The odd-size input factor cancels
in the count proof. NI is required on all words. For word circuits the
conclusion is **min t n ≤ k * randCount**. PINI implies this same bound
by `IsPINI.isNI`, checked in `capped`. The real two-share circuit in
`order_counterexample` has four tapes and order-three PINI and NI.
Two divides four. Neither three nor eight divides four. This refutes
the uncapped exponent and divisibility by q. It is consistent with
both capped statements. At t = 0 or n = 0 the exponent is zero.
At q = 2 direct wiring needs no words. For fitting powers of two
above two the odd-divisor argument does not apply. At positive width
and at least two shares `CorrectA2BQ.fit` already gives fit for a
nonempty tape. At width zero singleton word values make natural
correctness possible even for large q.

For N shares at t < N, `shifts` uses `(m+1)*(N-t) ≤ N`, fit, correctness,
PINI and a projection width d ≤ k. `BlockLaw.dvd` takes q > 2 and
d equal to its ceiling binary logarithm. Independent translations
give d bits per block for odd q and d−1 for even q. At t = 0 only
m = 0 fits. At full order on n+1 shares one can take m = n.
`wordCostsQ n k q t` ranges over well-formed ordinary word circuits
with this correctness and PINI. Completeness is unnecessary in the set.
`a2bQ_word_interval` uses `2 < q` and `2*q ≤ M` for a feasible balanced
tree upper end. For (k,q) = (13,3329) and (24,8380417) the lower ends
are respectively `ceil(12*n/13)` and `ceil(23*n/24)` words. They grow
linearly. At widths 12 and 23 the block bound alone gives n words.
At q = M and k ≥ 2 it gives `n - n/k`.

For three trits the two-bit alphabet gives `blockBits 3 = 2` and
m = 2, hence 16 divides the tape size. Two words are necessary.
`Trit.plus_val` checks the nine canonical input pairs. The two
successive merges use 2 and 6 words. The delayed third input adds
two gates to 88 and 186. The ordinary `stable` circuit has 276 gates
and supplies the upper end 8.

`Rail.joint` couples one control bit and one low payload, even with
dependence on the high mask bit. `pick_twice` combines two opposite
orientations with the high mask bit. The second call changes share
zero locally and uses the same random port. Each appended wire retains
a single-probe simulation. Each field in the full program uses five
choices. `restore` needs k ≥ 2 to separate top and bottom positions.

`short_domain` checks all widths and moduli. The short program uses
one word and `10*max 1 k + 31` gates. At width zero it costs 41 and
is correct on the singleton word alphabet. With q = 0 correctness is
vacuous. At positive width q = 1 always fits the short program and
q = 2 needs k ≥ 2. At larger q the exact condition remains `2*q ≤ M`.
Its SNI order is one and PINI holds at all orders. For `0 < q ≤ M`,
`smallA2BQ` uses direct wiring for q ≤ 2. For q > 2 the gate counts
are `10*k+31` or `10*k+182` according to the spare bit, with 1-SNI
and one word. At every positive order it attains the minimum in
`wordCostsQ 1 k q t`. At q = M > 2 the full program applies.

### Evaluation coverage and proof hygiene

I ran all eight original tests separately with a 60 second limit.
Elapsed seconds including startup were 2.6 for Threshold, 21.1 for
Decode, 6.6 for RegisteredDecode, 2.5 for DecodeCosts, 2.6 for
OrderMath, 2.0 for Trit, 3.4 for Linear and 2.7 for FullWidth.
The coverage table agrees with the guards subject to the q = 2
exception above. The decoder seeds specify tape patterns. At zero
and one share all seeds give the empty tape. The comparison guard
in Decode uses a single pattern. FullWidth checks the selection
formula through width six and the complete program through width
three. The fast order-one guards and the two extra guards in Scope
are compiled evaluations. The other declarations in the three review
tests are kernel checks.

I profiled Trit, FullProgram, Small and Order individually. Each
completed in under five seconds including startup. I found no
near-limit kernel decision or naming problem. `prefix_const_transfer`
and `reduce_with_transfer` repeat the proof that the constant sharing
is known. `BlockBounds.even` proves the same half-width equality twice.
The two pair-positivity proofs in DecodeCosts and RegisteredCosts
overlap. `Trit.first_refl`, `Rail.mapped` and `Rail.keep_old` appear
local to their files. A shared constant-sharing lemma, one local
half-width equality and private proof helpers would suffice.

The sixteen earlier library edits address the substantive findings of
`P5c.md`, including both `RoundTrips` comments, `Preserves`, low bits,
fit, canonical inputs, positive order, the all-zero tuple, depth and
the table outputs. The earlier statements are unchanged. The addition
in Reduction is separate from the earlier transfer theorem.

## Improvements

1. State the exact interval contract and the common raw decoder equation
   beside the two correctness theorems. The kernel checks distinguish
   the interval's range from the modular tree's range.
2. Compare the two table translations by name and record the width-two
   reversal alongside the tape minimum.
3. Put the capped NI inequality and the block inequality in one table
   with the two concrete moduli, using bits, words and tape cardinality
   in separate columns.

## Not examined

I did not open papers, examine physical devices, enumerate large
tapes, evaluate large register depths or profile every declaration.
I used the coordinator's mechanical checks as supplied.

## Not done and open points

The exact all-share decoder domain, the exact three-trit word minimum,
the gate minimum, and a registered version of the linear witness are
**not proved** here. The review changes no library declarations.

## Sources

* **V**. Local README, research README, fourth-pass section of
  `docs/directions/P5.md`, theorem and test sources identified above
  and the revised passages from the earlier review. The following
  literature comparisons use local research note 02, sections 2, 3,
  7 and 9, and note 04, section 1.1. Their evidence grades apply to
  the papers. No paper received a full-text check in this review.
* **M**. FIPS 203 uses nearest-integer compression to one bit for
  message recovery. Bos et al. on masked Kyber and the high-order
  comparison work of Bhasin, D'Anvers, Heinz, Pöppelmann and
  Van Beirendonck are relevant to masked decoding and ciphertext
  comparison. **D**. Comparing a reconstructed word with a public
  threshold differs from checking a whole recomputed ciphertext.
  I know no earlier statement of these exact two decoder programs,
  their Lean domains and their matched cost inequalities.
* **D**. Note 02 rows 14, 16 to 18 and 21 cover Barthe et al. on
  modular prefix addition and cubic SNI conversion, Schneider,
  Paglialonga, Oder and Güneysu on quadratic prime conversions and
  bitwise B2A for general q, Bos et al. on Kyber, and Bronchain and
  Cassiers on bitsliced PINI. Rows 20, 22 and 23 cover the tables of
  Coron, Gérard, Montoya and Zeitoun, D'Anvers's one-hot A2B and B2A
  by modulus change from Coron and coauthors. These are precedents
  for modular conversion. The local B4 one-word word converter and
  the earlier table minimum are direct inputs here. I found no matching
  shared-port selection count or three-trit interval in those notes.
* **D**. Note 02 hardware rows 2, 3, 5, 7 and 8 cover Fritzmann et al.,
  Bache and Güneysu, Assael and Elbaz-Vincent, Norga et al. on X2X
  and Zhu et al. They cover prime conversion, pipelined adders,
  modular arithmetic, word NI or a relaxed model. The present robust
  result counts the actual registered comparison and rounding program.
* **D**. Note 04 gives the Belaïd et al. bound of d+1 fresh bits
  for d ≥ 3 in binary multiplication compression. Its gate restrictions
  and task differ. The project's earlier word block bounds and residue
  parity bound are closer. The search of this project found no earlier
  conversion randomness lower bound covering these marginal and
  residue-block statements. This is a limit of the search.

## How to check

```sh
timeout 60 lake build MaskingTest.Review.P5d.Decoder
timeout 60 lake build MaskingTest.Review.P5d.Tapes
timeout 60 lake build MaskingTest.Review.P5d.Scope
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/Threshold.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/Decode.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/RegisteredDecode.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/DecodeCosts.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/OrderMath.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/Trit.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/Linear.lean
timeout 60 lake env lean MaskingTest/Explore/PINIModQ/FullWidth.lean
```

## Deviations from the rules

None.
