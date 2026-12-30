# Third review of conversions modulo q

## Verdict

Accept with corrections. I found no false main Lean theorem. The general
`RoundTrips` comment promises more than its fields imply. A kernel example
meets every field and changes the natural residue. The concrete round trips
use fitting moduli. Several descriptions omit conditions on correctness,
input representatives, width or order. The registered circuits use their
actual glitch extensions. The 20 measured cost triples agree with the report.

## Goal

Review both parts of the third pass through `813b13a`, including
`d8e9470`. Check the semantics, the boundaries, the evidence and the
comparisons in the third pass of `docs/directions/P5.md`. Below, library
files are in `Masking/Explore/PINIModQ/`, original tests are in
`MaskingTest/Explore/PINIModQ/`, and review tests are in
`MaskingTest/Review/P5c/`. Write `M = 2^k` and `j = ksRounds k`.

## Results

### Findings

| Severity | File and declaration | Evidence | Proposed text |
| --- | --- | --- | --- |
| Wrong | `RoundTrips.lean` 13 to 15 and `RoundTrips.arithmetic` | See `changed_residue` in `Scope.lean`. The definition of `CanonicalSharing` also compares words. The structure assumes only a nonzero modulus. | “The arithmetic round trip preserves the decoded word and returns canonical shares on canonical input. For `q ≤ 2^k` it preserves the sum modulo `q`.” Use this for the field and the module. |
| Misleading | `RobustRecA2B.lean` `robustRecA2BQ_isRobustProbingSecure`, `RegisteredWord.lean` `robustToWord_isRobustProbingSecure`, `Minimum.lean` `minRandRobustA2BQ_isRobustProbingSecure` | `Fibres.lean` proves that all three programs fail the stated sampling property at two shares, width 2 and modulus 5. All words are below 5. Fixing share 1 to 2 excludes decoded word 1, which occurs at `(1,0)`. | “For `0 < q ≤ 2^k`, uniform canonical shares protect against fewer extended probes than shares.” For the minimum witness specify two shares and order one. |
| Misleading | `P5.md` 794, `ChangeNecessary.lean` `PairedInputs.dvd_card`, `Change.lean` `dvd_of_isNI_change` | `sum_of_paired` transfers a statistic. The divisibility step uses `Preserves`. At two shares, width 2, source 2, target 3, constant zero output has NI and the paired inputs exist. A singleton tape gives neither `3 ∣ 2` nor `3 ∣ 8`. See `Scope.lean`. | “For finite samples and tapes, paired families for zero and one, `1 < q`, `Preserves E P q G` and NI at order at least one imply `q ∣ card A * card R`. For canonical source residues, at least two shares, uniform word tapes and `1 < p,q ≤ M`, this gives `q ∣ p*M`.” |
| Misleading | `Parity.lean` `two_dvd_card_of_isNI_a2bQ`, `one_le_randCount_of_isNI_a2bQ` and `OutputFit.lean` `fit_of_outputs` | The constant example has one tape. The complete correct NI wiring at `k=1,q=2` uses zero words. Constant outputs at `k=1,q=3` have simulatable proper projections. See `Scope.lean`. Report rows 886 and 897 include the missing conditions. | “With at least two shares, `2 < q ≤ M`, `CorrectA2BQ` and positive-order NI, every finite tape has even cardinality. A word circuit then needs a random word.” For fit use “At positive width with at least two shares and a finite nonempty tape, `CorrectB2AQ` and simulation of all proper output projections imply `q ≤ M`.” |
| Misleading | `RegisteredA2B.lean` `robustA2BQ_correct`, `IntervalTree.lean` `treeValue_represents`, `RobustRecA2B.lean` `robustRecA2BQ_toNat`, `ToWord.lean` `toWord_toNat`, `RegisteredWord.lean` `robustToWord_toNat` | A single raw share 3 at width 3 and modulus 3 passes through unchanged. Two zero shares at width 3 and modulus 5 give 3 on every tape. See the raw equations and `Domains.lean`. | Prefix each value claim with “For `0 < q`, `2*q ≤ 2^k` and each input share below `q`”. In the decoder claim use “the output XOR equals the residue decoder under these conditions.” |
| Misleading | `ChangeSufficient.lean` `changeRow` | For `k=1,q=3,a=b=x=y=1`, the residue is 2 and the word is 0. See `Scope.lean`. | “Take the low `k` bits of the canonical representative. It fits when `q ≤ 2^k`.” |
| Misleading | `RobustRecA2B.lean` `robustRecA2BQ_depth_le` | `Counts.lean` proves depth 10 at `n=2,k=1,q=1`. The displayed product of logarithms is zero. | “For `k ≥ 2` the register depth is at most `10 * Nat.clog 2 n * Nat.clog 2 k`.” |
| Misleading | `OneWord.lean` `oneRandRobustA2BQ` | The description suggests two register outputs. At positive width `Table.collect` combines registered rows by XOR. `Counts.lean` evaluates the two output flags to false and true at widths 1, 2 and 3. | “A registered table returns the XOR of selected rows and a registered mask. It uses one uniform word.” |
| Misleading | `FoldWidth.lean` `a2bQ_zero_positive` | The input is identically zero. In the open gap `wordFold 5 [2#3,0,0] = 0` by kernel computation. | “For `2^k < 2*q` and `q < 2^k`, the all-zero tuple of length at least two gives a positive result on every tape.” |
| Weak | `P5.md` 745 to 751, 913 and `Interval.lean` | Eight large interval triples print via `#eval`. A change of their values need not fail the build. | “The interval triples are printed measurements. The small interval examples have guards.” |
| Weak | `P5.md` 798, `RegisterIndex.lean` `indexedCircuit_eq` | The proof identifies circuits pointwise. It makes no claim about evaluation frequency. | “Boolean evaluation of the tags gives the same register predicate and circuit.” |
| Weak | `P5.md` 889 to 891 and `Minimum.lean` | The surrounding discussion and row 888 give the table cost. The isolated minimum rows omit it. | “For `q > 2` the witness is a table with `10*4^k + 11*2^k + 2` gates, with registers erased in the ordinary version. The minimum concerns random words.” |
| Cosmetic | `RegisteredTree.lean` `RegTree.join`, `P5.md` 627 on `RegSum.constant` | The length and height constraints allow two copies of the same singleton. The split in `build` supplies separate positions. The literal has depth zero. | “Join two lists at equal stage. The root construction uses disjoint positions.” For the constant use “XOR the depth-zero literal with a local zero at the incoming depth.” |

The counterexample uses actual refresh circuits. In `Scope.lean`,
`refresh_roundTrips` proves all five fields whenever `2*(M-1) < q`.
For two shares `wide_modulus` identifies the decoder with word addition.
Each canonical fibre is then a word-addition fibre for the corresponding
truncated secret. At width 1 and modulus 3, `changed_residue` uses
`fullRefresh` and `addRefreshTwo`. Mask 1 sends `(0,0)` to `(1,1)`.
Both tuples decode to zero. The natural remainders are 0 and 2.
The structure accepts arbitrary gadgets satisfying its fields. The
example concerns this contract. The concrete compositions in the file
have the fit hypothesis.

### Checked and found correct

* **Circuit and observation model.** `RegSum.add`, `RegTree.root`,
  `RegInterval.root` and the sequential conversion in `RegisteredWord`
  emit one program each. Each has valid outputs and complete ports.
  The first two register predicates are definitionally the program tags
  (kernel examples in `Counts.lean`). The indexed versions use the marks
  equalities. The security arguments use `Stage.secure`, actual register
  boundaries and unions of extended observations. Parallel intervals
  use separate tapes and their original share indices. A saturated
  request may take all remaining input indices. All-order PINI includes
  order zero. Probing claims use order `n-1` for positive `n`.
* **Values.** For `q > 0`, `addition_width_iff` assumes a nonempty tape
  and the sign-test implementation at positive share count. Its natural
  criterion is `n=0 ∨ k=0 ∨ 2*q≤M ∨ q=M`. The fold and balanced A2B
  criteria replace `n=0` by `n≤1`. Empty tuples encode zero. A singleton
  tree passes the input through. At width zero the sole word is zero.
  At `q=M` subtraction of the modulus does nothing. At `M/2 < q < M`
  the sign test already fails on two zeros. The fold uses an all-zero
  witness. The balanced proof uses indistinguishable partial sums.
  At positive width and `q>M`, the pair `M-1,1` needs the value `M`.
  For word equality the balanced criterion is
  `n≤1 ∨ 2*q≤M ∨ M ∣ q`. Multiples of `M` preserve low bits. This
  includes width zero. The two criteria cover `recA2BQ`,
  `robustRecA2BQ` and `robustToWord`. In `Domains.lean` the kernel also
  checks `robustA2BQ_raw`, `toWord_raw`, `natural_domains` and
  `word_domains` for the other two implementations. These use induction
  on the full registered tree and the actual `seqCircuit` output equation.
* **Sampling.** `RobustCanonicalProbing` samples canonical tuples and
  independent tapes. For `0 < q ≤ M`, `canonicalEquiv` transports
  additive privacy over `ZMod q` with `n+1` shares and `n` probes.
  The sign-test width condition is unnecessary here. Unrestricted
  `IsRobustProbingSecure` samples full word-decoder fibres. Completeness
  exposes the input observations. Privacy forces equally many word
  representatives per residue, hence `q ∣ M` for at least two shares
  in this range. Equal counts suffice by the residue privacy theorem.
  Empty fibres can give vacuous count identities. For `n=2,k=2,q=7`,
  `wide_modulus` even gives ordinary addition and private input shares
  though `7 ∤ 4`. That lemma concerns decoding. At `q=1` canonical
  inputs are all zero. At one share the probing order is zero.
* **Larger moduli.** The kernel proofs `full_fibres` and
  `canonical_fibres` in `Fibres.lean` give exact statements. Write
  `N ≥ 2` for the share count. Under `q > M`, both experiments give
  privacy at order `N-1` for a complete robust PINI word conversion
  exactly when `M ∣ q` or `N*(M-1) < q`. In either case the decoder is
  word addition. Otherwise fix the last `N-1` shares with sum
  `q-(M-1)`. Surjectivity and privacy would allow a completion to word
  `q % M`. A total below `q` differs from `q` by 1 through `M-1`.
  A total equal to `q` decodes to zero. Neither gives the required
  word. All words satisfy the canonical range in this case, and the
  residue labels cover all word labels. Combining these cases with
  the fitting results replaces `q ∣ M` by `q ≤ M` for canonical
  sampling, leaving both larger-modulus alternatives unchanged.
* **Costs.** The four adder increases over registered word addition
  start at one share except for randomness, which starts at two.
  The four full-tree increases over `robustKsA2B` start at two.
  Against `recA2BQ` the full registered tree uses more gates from two,
  saves words at two and three and uses more from four. The interval
  tree saves gates and registers against the full tree from two, words
  from three, and has equal depth at every size. All four costs exceed
  `robustRecA2B` exactly from two. Against `recA2BQ` the interval tree
  has positive depth, positive registers, more gates and fewer words
  exactly from two. The overhead identity in row 738 gives the signed
  gate difference and the saving `(2*j+1)*P`. Both trees have zero
  costs through one share. I checked the level sums, the bounds
  `106,56,5`, the fixed-parameter growth statements and the depth
  condition in rows 719 to 738.
* **Word output.** `toWord` composes `recA2BQ` and `recB2A`. The
  sum retains the raw word. The composition has SNI at `n-1`, PINI at
  every order, and the stated bounds `65,14`. The registered version
  has bounds `184,103,10`. Its depth adds both component depths at
  positive share count, including the nonempty B2A at one share.
  The canonical probing statements do not require unrestricted privacy.
* **Change of modulus.** All six equivalences have `n+2` shares,
  `1≤t`, `1<q≤M` and, for residues, `1<p≤M`. Both classes require
  well-formed complete unary circuits, fixed independent uniform word
  tapes and perfect PINI on all inputs. The registered class also fixes
  the tags and real extension. `Preserves` constrains only tuples in
  `P` with decoded value below `q`. It requires the sum in `ZMod q`
  on each tape and permits any word representatives. Pairing
  `(a,s-a,0,…)` for secrets 0 and 1 transfers each marginal by NI.
  The sum gives `q ∣ p*M^w`. The odd factor divides `p` and the
  power of two divides `M`. Conversely, the coefficients satisfy
  `a+b=1, a*p=b*M=0`. A registered table computes the source word.
  Registered B2A and the local map on delayed shares cancel both
  carry terms. `Lookup.universal` ranges over all `M^N` tuples for
  `N` shares. `binary` nests word lookups. This exponential existence
  construction also works on raw inputs. Replacing registers by a
  zero shift preserves wire values and yields the ordinary case.
  Word addition takes `p=M`. XOR uses the earlier B2A count and a
  registered word B2A. Both criteria reduce to `q ∣ M`. At `p=1`
  the second secret is unavailable. At `q=1` a zero target suffices.
  Order zero supplies no single observation.
* **Tape minima.** `CorrectA2BQ.fit` uses positive width, a nonempty
  tape and at least two shares. The NI rectangle gives the impossible
  equality `0 XOR 2 = 1 XOR 1` for an odd tape when `2<q≤M`.
  All four minima have two shares, `1≤t`, `0<q≤M`, well-formed
  circuits and natural correctness on canonical inputs. Registered
  competitors require true tags. Completeness holds for the witnesses
  and is unnecessary for competitors. Direct wiring works at 1 and 2.
  Otherwise the one-word table evaluates the decoder even on raw words,
  with `2*M+3` registers and depth two. Its robust PINI proof matches
  the common mask and uses zero unselected rows. The ordinary witness
  uses `stable`. For B2A, `full_order_dvd` gives `q^n ∣ card R` at
  positive width and modulus for `n+1` shares, weak correctness and
  order-`n` SNI. Divisibility is automatic for an empty tape space
  or at `n=0`.

### Evaluation and proof hygiene

* `Counts.lean` has compiled guards for all three real programs at
  2, 3 and 4 shares for each of `(13,3329)` and `(24,8380417)`, plus
  both eight-share interval programs. For the first two columns it
  uses the equal indexed circuits, as in `RegisteredInstances`.
  It checks four `robustToWord` triples and the width 1 to 3 table
  costs and output tags. The two examples about tags and depth are
  kernel proofs. `Scope.lean`, `Domains.lean` and `Fibres.lean` contain
  kernel proofs. I checked the dependencies of the eight named review
  theorems with `#print axioms`. They use only `propext`,
  `Classical.choice` and `Quot.sound`.
* `Addition` builds a width-one exhaustive guard, sampled cases and
  kernel proofs of the universal two-share check and two reduction
  decisions via correctness equivalences. Its `main` runs the full
  width-two sum enumeration or a width-three SNI or PINI computation.
  `RegisteredWide` guards 2, 3 and 4 shares at width 24. Its `main`
  checks eight shares at both widths. `RegisteredInstances` has width
  13 guards and kernel cost equations including eight shares. The pass
  reports separate successful executions as evaluations in rows 913,
  916 and “How to check”. The module builds never invoke `main`.
* I checked the ranges and quantifiers in rows 912 to 923.
  `RegisteredProbes` tests both clauses with extended observations
  and multiplicities. `OneWord` enumerates raw inputs and masks on
  the stated small cases. `Domains` uses the balanced function for
  its grid. `MinimumMath` uses four tuples. The tree and word runs
  use selected tapes. The change examples include kernel witnesses.
  The direct checks agree with the supplied spot checks.
* Single-thread elaborations in seconds were 14.4 for `RegisteredProbes`,
  26.9 for `Interval`, 7.7 for `RegisteredWord`, 4.9 for `OneWord`,
  23.9 for `RegisteredTree`, 4.3 for `RegisteredWide`, 3.7 for
  `RegisteredInstances` and 8.5 for `Addition`. The longest review
  build was `Counts` at 51.1 s. A profile of `IntervalComparison` took
  4.3 s including startup. I saw no near-limit kernel decision or
  naming issue. The changes to earlier library files concern comments.
* `IntervalComparison.scale` and `pair_pos` repeat tree facts covered
  by `PINIConv.Direct.tree_pairs` and `pair_pos`. Its `bound` has the
  same role as the private `TreeBounds.tree_le_root`. The private
  equality helpers in `IntervalMerge` and `PINIMixed/DisjointMerge`
  also overlap. `Lookup.selected`, `RegInterval.join_value` and
  `adder_refl` appear local to their proofs. They could be private
  if the public interface is revised.

## Improvements

1. State natural preservation under `q ≤ M` as a consequence of
   `RoundTrips.arithmetic`. Use the exact privacy criteria of
   `Fibres.lean` to document what the two sampling laws mean beyond fit.
2. Use one raw tree equation for all four balanced implementations.
   The review proofs give the two missing domains and separate the
   width requirements of arithmetic and decoder equality.
3. Guard the measured interval rows and put the table size next to
   the tape minima. This lets a reader compare the actual cost of
   attaining one word with that of the polynomial circuits.

## Not examined

I read both standalone drivers but did not run them. I did not build
the eight-share cubic circuit, evaluate large depths, profile every
proof, repeat the coordinator's mechanical checks or inspect a hardware
implementation. I did not open papers or independently verify their
results.

## Not done and open points

General tape minima above two shares, minimum gate and register costs
and polynomial size for every feasible modulus change are **not proved**
here. Variable tape lengths and approximate simulation lie outside
the predicates. No change to library statements is needed for the
findings above.

## Sources

* **V**. The third pass of `docs/directions/P5.md`, its library and
  test files, the changes to older files, and the relevant review
  statements from `docs/reviews/P5.md` and `P5b.md`. The earlier local
  reviews already give fold and tree criteria, residue sampling and
  output laws. The new library treats actual registered programs and
  factors the width proof through the raw function.
* **V**. Local `docs/research/README.md`, sections 2, 3, 9 and 10 of
  `02-conversion-algorithms.md`, and the security and lower-bound
  discussions in notes 03 and 04. The following comparisons use the
  local notes. Their evidence grades apply to the papers.
* **D**. Note 02, rows 14, 16 to 18 and 21, gives Barthe et al. on
  modular prefix addition with strict headroom and cubic SNI A2B,
  Schneider, Paglialonga, Oder and Güneysu on quadratic prime
  conversions and bitwise B2A for general moduli, Bos et al. on
  Kyber, and Bronchain and Cassiers on bitsliced PINI. These precede
  the modular algorithms and the quadratic order of growth. The
  reviewed statements include equality at the width boundary, exact
  level sums and the distinction between two sampling experiments.
* **D**. Rows 20, 22 and 23 cover Coron, Gérard, Montoya and Zeitoun
  on table conversions, D'Anvers on one-hot A2B and Coron, Gérard,
  Trannoy and Zeitoun, also with Lepoint, on B2A via a modulus change.
  Their bit inputs, power-of-two cases or sources of randomness
  matter. The notes give no matching necessity and sufficiency theorem
  for `Preserves` or four exact word minima for the two-share table.
* **D**. Hardware precedents in section 3 include Fritzmann et al.
  on prime conversions, Bache and Güneysu on pipelined HPC2 adders,
  Liu et al. on A2B, Assael and Elbaz-Vincent on modular arithmetic,
  Shahmirzadi and Hutter on B2A, Norga et al. on X2X with word NI,
  and Zhu et al. on first-order conversions in a relaxed robust model.
  The notes give no equivalent all-order interval cost identities,
  registered conversion to word addition or exact domain comparisons
  for these particular sign-test programs.
* **M**. Knuth and Yao on discrete sampling and Lumbroso on uniform
  integer generation allow variable bit consumption. **M**. The
  rejection samplers in FIPS 203 and FIPS 204 draw public residues.
  They use a different sampling experiment from a fixed masking tape.
  **D**. Equal preimage counts for a uniform tuple of `m` residues
  require `q^m ∣ M^w` for `w` independent uniform words. The local
  sampling result gives the finite-source comparison. The NI proof
  additionally derives a count constraint without requiring uniform
  output in `Preserves`.

## How to check

```sh
timeout 100 lake build MaskingTest.Review.P5c.Scope
timeout 100 lake build MaskingTest.Review.P5c.Counts
timeout 100 lake build MaskingTest.Review.P5c.Domains
timeout 100 lake build MaskingTest.Review.P5c.Fibres
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/RegisteredProbes.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/Interval.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/RegisteredWord.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/OneWord.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/RegisteredTree.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/RegisteredWide.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/RegisteredInstances.lean
timeout 70 lake env lean -j1 MaskingTest/Explore/PINIModQ/Addition.lean
timeout 60 lake env lean -j1 --profile Masking/Explore/PINIModQ/IntervalComparison.lean
```

## Deviations from the rules

None.
