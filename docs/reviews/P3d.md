# Independent review of the fourth pass on registered conversions

## Verdict

**Accept with corrections.** I found no false main Lean statement or incorrect cost entry. Both conversions have robust PINI proofs for the emitted circuits and their own glitch extensions. All 48 counts read from the circuits matched the tables. The four review modules built by name. Two original tests, `RobustRecB2A` and `Timed`, each reached the local 70-second limit.

## Goal

Review both parts of the fourth pass through revision `5147b78`. Check the
models, hypotheses, security proofs, cost comparisons, evaluation claims
and hardware interpretation against the fourth pass of
`docs/directions/P3.md`. Include the changes to earlier comments and the
earlier definitions on which these results depend.

## Results

### Findings

Line numbers refer to the reviewed revision. In the tables, `P3.md` means
`docs/directions/P3.md`. Library filenames are relative to
`Masking/Explore/PINIMixed/`. Test filenames are relative to
`MaskingTest/Explore/PINIMixed/` unless a path is given.

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | `P3.md` 952, 955, 1281 to 1292. `FourMessage.lean` 81, `isLeast_regCount_isRobustPINI_b2a_four`. `JointMin.lean` 135 and 180, `jointTwo_cost` and `jointTwo_minima`. | The summary and open intervals omit parts of the domain. Lines 952, 1138 and 1182 give the order in some places. The upper bound at 956 allows order zero. The lower bounds require `1 ≤ t`. At order zero the two weighted minima are zero at every width by `Scope.lean`, `weighted_zero`. The class also constrains the register marks. | Introduce the minima and the open intervals with “All minima and open intervals here concern well-formed two-share circuits in `registeredCosts` that implement the conversion, satisfy `c.isReg = isRegGate c.program` and have robust PINI at `t ≥ 1`.” Use “Two registers are necessary and sufficient in this class for four-bit B2A.” For `jointTwo_cost` use “The common circuit is well formed and complete, with explicit marks, 15 gates, one word, two registers and depth one.” For `jointTwo_minima` use “At width two and positive order the same circuit minimizes every natural weighting of words, registers and depth in both two-share classes.” |
| Misleading | `P3.md` 953 to 954. `AddressBound.lean` 127 to 141, `a2b_registers_lower`, `not_implements_a2b`. Related `MessageBound.lean`, `pad_lower` and `width_le_four`. | The short descriptions omit the decoder arguments. Lines 1143 to 1150 state them correctly. With the same XOR address and the identity pad permutation, giving the left decoder the extra argument `r` permits both pointwise identities at every width. The example in `Scope.lean` proves this. It makes no security claim. | Use “In the exchange of lines 1143 to 1150, let `b = y XOR r`, let `S(x,r,·)` permute the pad, and use only `L(x,p,b)` and `R(y,r,S(x,r,p))`. A single word for the first message requires `k ≤ 4` for B2A or `k ≤ 3` for A2B. For A2B with `k ≥ 1`, the first message needs at least `2^(k−1)−1` bits.” Prefix the two A2B comments with “For these exchange views”. Keep the unrestricted minima open. |
| Weak | `P3.md` 941 to 942, 949 and 957. `OffDiagonal.lean`, `off_correct`, `off_cost`. `DisjointMerge.lean`, `add`. `RobustRecB2A.lean` 117, `robustRecB2A_depth_le`. `IntervalDirect.lean`, `directB`. | An off-diagonal row needs an entry to start the XOR. The merge constructor needs `2 ≤ l+r`. The positive-share B2A branch incurs the final addition and refresh. The direct B2A gate formula at one share would give `5*j+2`, while the direct circuit has size zero. The detailed cost section handles these cases. | Use “For `n ≥ 2` and a zero diagonal the specialized product saves four gates per index.” Use “Merge two intervals with `l+r ≥ 2`.” Use “For positive `n`, B2A adds one prefix addition and a registered refresh to the tree. At zero shares the circuit is empty.” Use “`countsA` and `countsB` apply to all `n`. `directB` requires `n ≥ 2`. The direct counts vanish at `n ≤ 1`.” |
| Weak | `P3.md` 946, 951 and 961. `IntervalBounds.lean`, `IntervalMaskBounds.lean`, growth theorems. `WidthRatios.lean`, `direct_ratios_small`. | The growth rows leave the fixed parameter implicit. The conclusion for small share counts gives the values of six real quotients. The proof uses the zero counts in the denominator. At one share the registered B2A gate numerator is positive. | Use “Each count is quadratic in shares at fixed width and logarithmic in width at fixed `n ≥ 2`.” Use “For `n ≤ 1` the direct counts vanish and Lean evaluates all six real quotients to zero.” |
| Weak | `P3.md` 691 to 704, description of `MaskedSum.simulate` reused at 1075. | “When it contains zero” follows a sentence about the complement of `A`. The proof tests the small union `D`. At two shares, two probes and `A = ∅`, the complement contains zero and leaves no free index. | Use “For `P.card + A.card < n`, set `D = A ∪ (O ∪ (S ∪ B))` using the internal output indices, refresh rows and inner requests. If `0 ∈ D`, choose a nonzero index outside `D` for the translation.” Put “For larger requests, `IsRobustPINI.all_orders` asks for the complement of `A`.” after the small-request proof. |
| Weak | `P3.md` 968 and 970. Tests `StageFacts.lean`, refresh guard, and `TreeDifferences.lean`, sample outputs. | The guard quantifies over one matching pair of tapes. The theorem in the library quantifies over a permutation and all tapes. For the three B2A samples, the two tape types have lengths 33 and 41. The review proves the precise relations in `Outputs.lean`. | Use “For two one-bit shares the check tests existence of a matching pair of refresh tapes.” Use “At three shares and width four, the two B2A outputs agree for each of three pairs of prefixes of the same word stream.” |
| Weak | `P3.md` 1011 to 1030, 1051, 1089 to 1094, 1113, 1139 and 1184, depth formulas and captions. | Lines 637 to 652 and 1293 explain stable inputs. The fourth-pass tables and individual latency claims omit that qualification locally. A mask register can have depth one in a product whose data registers have depth `d+1`. | Add at 936 “All depths count explicit register operations on the longest path to any gate during one execution with stable data and tape inputs. See Signal timing and composition.” Label the columns “Register depth, one execution”. |
| Weak | `StageFacts.lean` 12, module comment for `Stage.empty_cost`. | The proof uses `Stage` coverage and the raw tape label map. An unrestricted program can emit an unused constant with no shares. | Use “A zero-share stage has no probe labels. Its builder emits no gates and its tape is empty.” |
| Cosmetic | `DisjointMerge.lean` 25, `xor_split`. Test `Timed.lean` 5, `timing`. | The split uses a share index. The timing helper is public at the root and lacks a doc comment and the usual file header. Both elapsed times use the same starting clock. | Use “Split the XOR sum at a share index.” Add the standard header, put the timing test in `namespace MaskingTest.PINIMixed.Timed` and use `private def timing`. Label the second value “Cumulative elapsed time”. |
| Cosmetic | `MaskDirect.lean` 89, `rounds`. | The equivalence `ksRounds k = 1 ↔ k ≤ 3` is the case `j = 1` of `PrefixCosts.lean`, `prefix_interval`. I checked the shorter proof with just the existing import of `IntervalDirect`. | Use `by norm_num [prefix_interval]` for this proof. |
| Cosmetic | `PrefixCosts.lean` 84 to 99, `bczRand_le_coronRand_all` and `prefixAdder_minima`. `JointMin.lean`, `matchL`, `matchR`, `inputs`. | The new public bound repeats the local argument in the earlier proof. The two coupling lemmas and the input helper have only local uses in the reviewed tree. | When changes to earlier proofs are permitted, use `have hw := bczRand_le_coronRand_all n` at the repeated argument. For local helpers use `private theorem matchL`, `private theorem matchR` and `private def inputs` where API compatibility permits. |

### Checked and found correct

* Both interval trees are single registered circuits. Their proofs cover their
  own glitch extensions and every register mark in both directions.
* The adjacent composition proof handles a block that exhausts its local
  probe budget. The reduced product omits the gates charged as savings.
* The exact costs, boundary cases, strict comparisons, six limits for each
  growing parameter and both cost tables agree with the statements.
* The exchange bounds use pointwise correctness. The four-bit B2A minimum
  and the common two-bit optimum hold in the stated circuit class.
* The evaluation rows describe compiled checks. The reported timeouts
  carry no claim of a completed evaluation.
* The earlier comments on pin transport, stage premises, refresh rows,
  table selection and the one-register argument agree with the types.
  In particular `rowMatch` matches one candidate and `matchBus` matches
  the entire table with one permutation. The new
  `bczRand_le_coronRand_all` includes the cases of zero and one shares.

### From a stage to the probes on its circuit

`Stage.Reflexive` requires every label condition on each identical pair
of local inputs and tapes. The strict premise of `Model.Sim` for a block
of length `m` is `P.card + A.card < m`. In that case `simulateBlock` uses
the stage simulation. Otherwise `m − A.card ≤ P.card`. The simulator
can request the complement of `A` in this block. The inputs agree
everywhere, so reflexivity permits the identity permutation. This works
also for an empty block.

`adjacent_sim` partitions the internal labels by their sum type. It
restricts the requested output indices through `Fin.castAdd` and
`Fin.natAdd`. The union of the two extra input sets costs at most
`P.card`. `joinPerm` acts on the two separate tape segments. The
simulation uses no depth equality. `Stage.adjacent` requires equal
declared depths to emit both children at a common starting depth and
return pins at one ending depth. `Interval.build` chooses compatible
heights and delays short leaves. `Interval.convert` selects the requested
input and preserves its original share indices.

The example in `MaskingTest/Review/P3d/Stages.lean` tests the need for the
view hypothesis. A one-share identity wire can use a sufficient output
condition that both inputs equal zero. Its strict simulation only sees
the empty request. On two adjacent copies, take `P = ∅`, `A = {0}` and the
same input `(1,1)` in both runs. The left view cannot hold. Lean proves
failure of `Sim` for that choice of labels. The result concerns the
certificate. The identity wire itself is secure.

`Stage.secure` for finite output type uses the layout coverage of each
wire and the view implication for every wire in its glitch extension.
It also handles the constant `none` wire. A requested probe is charged
before extension. A single tape permutation matches all observed values
and gives equality in distribution. `IsRobustPINI.all_orders` handles
requests that already cover the input budget. Thus the two
`_isRobustPINI` theorems refer to the actual `c.glitchExt` under
`regInterp (wordInterp k)`. `flags_eq` covers the entire program,
`indexMarks_eq` gives function equality with `isRegGate`, and
`indexedCircuit_eq` transports the circuit results. Both `_marks`
theorems rule out missing and extra marks even on unused gates.

### Product and merge

`Product.column i` enumerates the successors through the swap of zero
and `i`. It visits each column other than `i` once. `offStage` retains the
labels, conditions and tape of `Product.model` and supplies
`sim := simulate (m+2) k`. Its builder proves coverage again for the
actual `offRow` signals. Applying `Stage.secure` gives robust PINI.
The disjointness hypothesis enters `off_correct` at decoding.
The kernel theorem `Stages.lean`, `off_iff`, proves that the precise
condition for `off` on any positive share count is zero XOR of all
diagonal ANDs. With both operands equal to the bit pair `(1,1)` the
two diagonal terms cancel. With both equal to `(1,0)` they do not.
`Merge.pad` makes each term zero separately.

For `n ≥ 2` the full row uses `5+9*(n−1)` gates and `3+4*(n−1)`
registers. The reduced row uses `1+9*(n−1)` gates and `1+4*(n−1)`
registers. It omits the diagonal second-operand register, the diagonal
AND and its register, and one accumulation XOR. It starts with the
first cross term. In `Merge.add`, a self-XOR supplies each local zero
and the concatenated shares already give the propagate sharing. The
two changes cancel in the gate difference. The same pair masks and
delays remain. `Merge.savings` is a numerical identity for all `n,k`.
The compiled checks in `Stages.lean` count operations on emitted products
at width two and emitted adders at widths one and four for `n = 2,3,4,5`.
They confirm the savings of `n` ANDs, `n` XORs and `2*n` registers with
the same word count.

### Conversion domains and costs

Both `_valid` statements give well-formedness and completeness.
Both `_implements` statements hold for every input and tape. The A2B
input uses addition and its output uses XOR. B2A reverses these
encodings. Security holds for every natural `t`. With `m+1` shares
`_isRobustProbingSecure` uses the corresponding input encoding at
order `m`. The statements have the following boundary cases.

| Case | Meaning |
| --- | --- |
| `n = 0` | Both programs have zero costs. Only the empty sharing occurs and it decodes to zero. The probing corollary takes a positive share count. |
| `n = 1` | The strict budget allows only the empty request. A2B is a wire. B2A computes the identity by adding zero and registering the refreshed row. Its costs are `(17*j+6,10*j+3,0,2*j+3)`. Lines 1096 to 1101 give these distinctions, including 23 gates at width one and 57 at width eight. |
| `k = 0` | The word type and every tape type are singletons. Positive word counts still count declared words. |
| `k = 1` | The two decoders agree. The prefix programs still execute one round. |
| `t = 0` | Only empty probe and output requests occur. The lower bounds for positive order need a separate premise. |

Write `j = max (Nat.clog 2 (k−1)) 1`, `D = 2*j+2`, `h = Nat.clog 2 n`,
`d = n−1`, `Q = n*d/2`, `u = min(n,2^h−n)`, `T = h*D`, `M = T+D+1`.
Here natural subtraction truncates at zero. Let `F,L,C` be
`Direct.pairCount`, `Direct.mass` and `Direct.leftCount` at `n`.
Primes denote values at `d`. Put `S = 2*F+L` and `V = u+n*h+d*(h+1)`.

* `robustRecA2B_split` for `n ≥ 2` splits at `l = n/2` and `r = n−l`.
  Add the child costs and the merge costs in lines 1018 to 1020.
  Balancing adds `(2^clog₂(r)−2^clog₂(l))*D` gates and as many
  registers. Depth is the greater child depth plus `D`.
  The totals are `(18*j*S−j*L+D*u,8*j*S+2*j*L+D*u,j*(S−L),T)`.
  At `n = 2^m`, `robustRecA2B_pow` uses `S = 2*n*d`, `L = m*n` and
  `u = 0`, including the single leaf.
* For positive `n`, `robustRecB2A_cost` uses that A2B tree on zero
  followed by `d` masks. Put `G = j*(18*n²−n)+4*n` and
  `R = j*(8*n²+2*n)+2*n`. The root adds
  `n+d+n*T+G+n²+d+d*(1+M)` gates, `n*T+R+n+d*M` registers and
  `d+2*j*Q+Q` words. Depth is `M`. Thus the B2A split and power
  formulas follow by substitution into the single A2B term. Recursing
  with the entire B2A cost on each child would charge the root again.
* Both `_depth_le` theorems require `k ≥ 2`. The bounds are
  `4*h*clog₂(k)` and `4*(h+1)*clog₂(k)+1`. The three counts in
  `_le` are bounded by `(38,20,2)` and `(78,47,5)` times
  `n²*(Nat.clog 2 k+1)` respectively. The `_quadratic` statements
  fix any width. The `_logarithmic` statements fix `n ≥ 2` and
  use `Nat.log 2 k`. These growth results concern counts.

### Comparisons and limits

In both `_vs_robustKs` comparisons the gate saving and register saving
are each strict exactly for `n ≥ 2`. The word saving is strict exactly
for `n ≥ 3`. The depths agree and the strict depth inequality is always
false. `robustRecB2A_difference` gives three additive equalities that
cancel the common root cost and an equality of B2A depths.

For every unregistered baseline in the next table, the gate increase
includes all registers plus the listed combinational term. The last
column gives the words saved by the registered A2B circuit.

| Baseline | Additional combinational gates | Words saved |
| --- | --- | --- |
| `recA2B` | `E = (j+1)*S−2*L−2*d` | `(j+1)*(S−L)/2` |
| `xorRecA2B` | `E` plus the tree sum of `1+(j−1)*(2*i²−i)` at internal lengths `i` | `(j+1)*(S−L)/2` |
| `piniRecA2B` | `6*j*F+2*(j−1)*L−d` | `j*F` |
| `sparseRecA2B` | `6*j*F+2*(j−1)*L−d+C` | `j*F` |

These are the four equalities of each A2B overhead theorem. In each
row the gate increase and word saving are strict exactly at `n ≥ 2`.
The four reverse strict comparisons against the direct circuits are
always false.

Against `piniRecB2A`, the combinational term is `7*j*n+3*n` for
`n < 2`. At `n ≥ 2` it is
`6*j*(F+Q)+2*(j−1)*(L+n)+14*j*(F−F')+(5*j+2)*(L−L')+3*n+2*min(Q,3)`.
The registered gate count is larger exactly for `n ≥ 1` and never
smaller. The signed word difference, registered count minus direct
count, is `2*j*(F+Q)−3*j*(F'+Q)+min(Q,3)`. It is zero for `n ≤ 1`,
`j+1` at two, `2*j+3` at three and `3−2*j` at four. It is negative
from five shares. Thus the saving holds exactly for `5 ≤ n` or
`n = 4 ∧ 4 ≤ k`. The excess holds exactly at two or three shares or
at four shares with `k ≤ 3`. This checks both sides of the width boundary.

The limit theorems use the real quotient of the registered count by the
direct count and `Tendsto` from `atTop` to a neighborhood. Each A2B row
applies to both direct baselines. Each B2A row uses `piniRecB2A`.

| Growing parameter | Fixed parameter | Conversion | Gates | Words |
| --- | --- | --- | --- | --- |
| `n` | any `k` | A2B | `18/7` | `2/3` |
| `n` | any `k` | B2A | `(54*j+1)/(21*j+1)` | `(6*j+1)/(9*j+1)` |
| `k` | `n ≥ 2` | A2B | `(36*F+17*L+2*u)/(14*F+5*L)` | `2/3` |
| `k` | `n ≥ 2` | B2A | `(36*(F+Q)+17*(L+n)+2*V)/(14*(F'+Q)+5*(L'+n))` | `2*(F+Q)/(3*(F'+Q))` |

For growing shares, `pair_step` bounds the difference of the two pair
sums by `2*d`. Both sums divided by `n²` tend to one. The mass identity
`L+u = n*h` and the bounds on the mass give the vanishing delay terms.
For growing width the coefficients of `j` include the short leaves.
The exact word ratio follows already from `2*j*F` and `3*j*F` for
`n ≥ 2`, even at width zero. At `n ≤ 1` the six direct denominators
vanish. Lean's convention for division by zero explains the six zeros
in `direct_ratios_small`. They give no relative hardware saving.

### Exchanges and the two-share optima

`RegisterPair.lean` restricts `Exchange` to three word expressions with
three arguments each. The pad map is injective for each fixed first
share and address mask. The left decoder has level one on input depths
`[0,0,1]`. The right decoder may ignore its received message. The
layout registers both messages in parallel and has two random words.
The function bounds allow arbitrary functions of the stated arguments,
a finite nonempty pad type and pointwise decoding on all inputs and pads.
They require no simulation hypothesis.

* For B2A at `k ≥ 3`, matching and iterating pad changes at addresses
  zero and two gives the pairs `(2*i+4*j,2*i−4*j)` modulo `2^k`.
  Their difference identifies the second index and one coordinate then
  identifies the first. `pad_lower` needs `2^(k−1)*2^(k−3)` pad values.
  At width five this is 64 values for a word with 32 values.
  `width_le_four` gives the general word bound. `not_implements_b2a`
  applies it to each `Exchange` at `k ≥ 5`.
* For A2B at `k ≥ 1`, put `H = 2^(k−1)`. The high bit of
  `H−1+b` for `b < H` detects a nonzero address. Each nonzero low
  address can change one coordinate independently. `a2b_pad_lower`
  requires `2^(H−1)` values and `a2b_registers_lower` gives
  `k*m ≥ H−1` for the first message in `m` words. At width four this
  requires seven bits. `not_implements_a2b` excludes the one-word
  exchange at every `k ≥ 4`.
* The example in `Scope.lean` sets `S(x,r,p) = p` and the right output
  to zero. With the extra argument `r` the left side can use
  `b XOR r = y` and return the decoded result. This isolates the
  restriction on the local view. Lines 1167 to 1169 and 1281 to 1288
  correctly leave circuits with other views or dependent registers open.

`Latency.lean` defines `registeredCosts` over `RegConversion k`, with
two input shares, two output shares, valid output wires, exact marks,
pointwise implementation and robust PINI at the given order. Completeness
of the source map is an additional property of the witnesses. The class
does not require it. The earlier test `MaskingTest/Review/P3c/Marks.lean`
shows why equality of the marks with the explicit operations matters.

At width four `four_implements` uses `v = x AND r` and the permutation
`p ↦ (p−2*v) XOR ((v >>> 1) AND 1)`. The two correction identities
use kernel evaluation. The layout gives security at every order.
The earlier general two-register lower bound gives the minimum at
positive order over the full class. The exchange capacity argument
alone would only restrict the message format.

At width two `jointTwo` registers `((x AND r) << 1) XOR (r AND 2)`
and `b = (y AND 1) XOR r`. The left output is `(x+b) XOR (b AND 1)`
and the right output is the second input XOR the first message.
`jointTwo_implements` gives both identities on every tape. The two
couplings for the registered design give robust PINI for all `t`.
For `t ≥ 1`, `jointTwo_minima` permits every `u,v,w : ℕ`, including
zeros, on words, registers and register depth respectively. It gives
`u+2*v+w` in each direction with the same witness. The 15 gates are
an exact count. Gate optimality remains unproved here.

For `k ≤ 1` direct wires attain zero in all three resources. For
`t = 0`, `weighted_zero` in the review uses a decode gate and a zero
gate in each direction at any width. For `k ≥ 2`, `regCount_mem_a2b`
gives membership at every order. The review theorem `register_choice`
compares its two actual witnesses. The ripple circuit uses fewer
registers through width 83. The counts are both 252 at width 84.
The interval circuit uses fewer from width 85. This comparison
establishes no global minimum at those widths.

### Stage facts, refresh and timing

`Stage.empty_cost` uses coverage of each gate and the label for each
raw tape entry. Either would supply a member of `Fin 0`. For any
output type `cost_bound` gives exact counts and depth at most
`if n = 0 then 0 else F.d`. With `Nonempty O`, `cost_exact` gives
equality. The earlier empty-output example in
`MaskingTest/Review/P3c/Stage.lean` has declared depth one and actual
depth zero.

`Recombine.couple_iff` applies to every set of rows. A permutation
preserving their incident masks matches all refreshed vectors exactly
when the inputs agree on those rows and have equal total XOR. On the
full set, including zero shares, the identity permutation works.
`Outputs.lean`, `pair_iff`, proves the same criterion for existence
of one pair of tapes. Cancelling the equal row masks and taking the
total XOR prove necessity. Applying the permutation to the zero tape
gives sufficiency.

The hardware interpretation of every depth in this review is one
execution. Primary values are fixed. A combinational gate takes the
maximum input depth and a register adds one and stops backward glitch
expansion. The program maximum includes unused gates. Inputs of
different depths may meet. In a product starting at depth `d`, a raw
mask at depth zero can feed a register at depth one and a gate with
data at depth `d`. Registered data reach depth `d+1`. The count omits
any delay line that a stream of fresh masks would need to reach this
local stage. It gives no clock period, throughput, transition-security
guarantee or storage budget for multiple executions in flight.

### Evaluation coverage

The following entries describe what the original checks test. A
`#guard` containing `decide` is still a compiled check. The independent
measurements and the kernel results follow the table.

| Test module | Coverage |
| --- | --- |
| `Merge` | Full product entries on disjoint words at width three, an independent three-row identity at width two and full adder formulas at 2 to 17 shares and widths 0 to 9. The reduced builder is exercised separately in the review. |
| `RobustRecA2B` | Decoding at `(2,2)` and `(3,1)`, `robustOne` at `(2,2)`, width-three counts and comparisons through five shares, one output at `(5,5)`. |
| `IntervalCounts`, `IntervalMaskCounts` | The wide counts are printed. The A2B guards check 0 to 6 shares at widths 0, 2, 4 and 6. The B2A guards check 0 and 1 shares at widths 0, 1, 2, 8, 32 and 64. The sixteen-share printout uses formulas. |
| `FourMessage`, `JointTwo` | The four-bit word identity over all four arguments, 64 offset pairs at width five and both two-bit identities. The two-bit left expression expands the single carry bit of `(x+b) XOR (b AND 1)`. |
| `Address`, `JointMin` | Bit flips at widths 2 to 6, the threshold through width 11 and nine register comparisons. The actual common circuit has both decoding checks, `robustOne` and the tuple of four costs. |
| `DirectCounts`, `StageFacts` | Both gate formulas, comparisons after charging registers, the A2B word relation and both B2A word inequalities through six shares at widths 0, 2, 3, 4 and 6. The zero-share delay has declared depth four and circuit depth zero. The refresh guard uses one pair of tapes. |
| `BitCones` | The one-bit conversions between words and Booleans are inverse. `tableOf` uses all four inputs and every tape on both shapes and both directions. The order-one check includes extended probes and output indices. The constant has a fixed value. The two A2B programs also run `robustOne`. The two B2A programs also check decoding. |
| `TreeDifferences` | Counts and savings at 0 to 4 shares and widths 1 and 3. Depth checks stop at two shares. The width-four sample input is `(11,7,4)`. The three streams are `5*i+s` modulo 16 for `s = 0,9,15`. |
| `RobustRecB2A`, `Timed` | The former includes one-bit decoding and `robustOne`, further counts and a three-share output. The latter times A2B construction and register counting at four sizes. Both timed out locally. |

Independent checks live in `MaskingTest/Review/P3d/`, namespace
`MaskingTest.Review.P3d`.

| File | Kernel-checked results | Compiled evaluations |
| --- | --- | --- |
| `Counts.lean` | At 16 shares and widths 32 and 64 both complete resource tuples follow from the cost theorems, `robustRecA2B_pow 4 k` and plain `decide`. | For each direction and each pair in `{2,3,4,8} × {32,64}`, read `size`, `regCount` and `randCount` from the actual circuits. All 48 cells agree. The 16 depth cells use `treeDepth` or `maskDepth`. The two sample tape lengths are 33 and 41. |
| `Stages.lean` | Failure of the adjacent view condition without reflexivity. Exact criterion `off_iff` for cancellation of the diagonal. | One-bit equal operands and actual counts of AND, XOR, register operations, all gates and words in the product and merge comparison. |
| `Scope.lean` | `weighted_zero`, the larger-view example and `register_choice`. | Decoding in both directions at width two for the zero-order witnesses and ten register comparisons, including widths 83, 84 and 85. |
| `Outputs.lean` | `pair_iff` and `output_iff` at every share count and width. | None. |

For example the eight-share, 64-bit programs give `(11952,5664,528)`
and `(19676,9591,899)` in gate, register and word order. At sixteen
shares and the same width the proved tuples including depth are
`(51456,23808,2496,56)` and `(81350,38297,4071,71)`.
I found no conflict with the supplied evaluation results.

In `output_iff` each tree takes its own finite prefix of a stream of
words. The two B2A output vectors agree exactly when the input XORs
agree and the first `n−1` stream words agree. At positive share count
the first output is the input XOR plus the sum of those masks. The
other outputs are their negatives. This accounts for the equality
in the three sample pairs even though their remaining tape lengths
differ. The theorem also covers empty vectors.

### Proof hygiene and timings

I profiled selected files separately on one worker. These times measure
this machine under shared load. They give no bound on a later run.

| File | Observation |
| --- | --- |
| Library `FourMessage.lean` | The two private decisions `send_delta` and `xor_delta` each cover 4096 triples. The profiler attributed about 1.14 and 1.16 seconds to `decide`. Separate copies of the two statements with the same private definitions used 28064 and 31183 heartbeats out of 200000. Neither required a higher limit. |
| Library `MaskDirect.lean`, `ShareRatios.lean` | The profiler recorded about 0.31 and 0.35 seconds of cumulative type checking respectively. |
| Tests `BitCones.lean`, `DirectCounts.lean` | Direct elaboration completed in about 6 and 16 seconds respectively. |
| Tests `RobustRecB2A.lean`, `Timed.lean` | Each reached the 70-second limit in a separate direct elaboration. No failed assertion was observed. The report also records a 60-second timeout for the older `BooleanTree.lean`. |

In `MessageBound.lean`, `cancelXor` is a private specialization of
`BitVec.xor_self` to the literal zero. The private `Rate.plus` and
`Rate.times` in `ShareRatios.lean` have counterparts in the private
`Scaled` helpers of `Masking/Explore/PINIConv/PriceLimits.lean`.
Those helpers are unavailable across modules. `Price.pair_limit` is
reused directly. The earlier review's `empty_stage` and `stage_cost`
are test declarations. The new library results add the register count
at zero shares and a bound for arbitrary output types. I found no
other name that obscures a main theorem's role.

### Literature and scope of the contribution

The numbers below refer to the local research notes. They describe the
project's search. No external paper was opened for this review. Evidence
from an abstract, a search result or a secondary source retains that
qualification. The comparisons marked D are calculations in this review.

* **Composition.** Note 03 §§1.7, 3.2 and 4 records PINI and the
  composition theorem of Cassiers and Standaert (2020, Proposition 3).
  It attributes the robust model to Faust, Grosso, Merino Del Pozo,
  Paglialonga and Standaert. The glitch composition rule requires clean
  gadget inputs in the account through Cassiers and Standaert (2021,
  Lemma 1). Transition results there use stronger conditions. Note 01
  §2.2 records FreeHold's Rocq proofs for Boolean compilation with
  glitches over GF(2). Here the stage proof transports incoming cones
  and splits a global request between blocks with different share counts.
  The notes contain no matching adjacent-block lemma with the saturated
  local case and a single emitted word program.
* **Hardware private circuits.** Notes 03 §4 and 04 §§1.3 and 2.1
  cover HPC1 and HPC2 by Cassiers, Grégoire, Levi and Standaert and
  HPC3 by Knichel and Moradi. At order `d` with `d+1` shares put
  `Q = d*(d+1)/2`. HPC1 refreshes one operand of a DOM AND and takes
  two cycles. HPC2 takes two cycles and uses `Q` fresh bits per bit
  product. HPC3 takes one cycle and uses `2*Q`. **D.** Packing `k`
  independent bit lanes gives these same counts in words. With
  independent refresh randomness HPC1 uses `Q+R` words for a refresh
  using `R` words. A full pairwise refresh gives `2*Q`. The notes
  specify no unique refresh cost for HPC1. The reduced product retains
  the HPC2 word count. The search of this project found no earlier
  matching proof of the four-gate saving per index in this merge.
* **Adders.** Note 02 §3 lists threshold adders by Schneider, Moradi
  and Güneysu (search result) and pipelined HPC2 Kogge-Stone, Sklansky
  and Brent-Kung adders by Bache and Güneysu. It reports
  `d*(d+1)*((k−1)*(log₂ k−1)+1)` random bits for their Kogge-Stone
  design. It gives no exact cycle counts for these adders. **D.** In
  the local word construction one initial product layer and `j`
  dependent updates at depth two per layer give `2*(j+1)` stages.
  Parallel updates account for `2*j` products and `2*j*Q` words.
  The calculation concerns this program.
* **Conversions and growth.** Note 02 §§2 and 6 describes the CGV14
  use of random arithmetic masks, A2B, secure addition and XOR
  recombination, and the quadratic share cost with logarithmic width
  cost using a prefix adder. It also lists the quadratic variant of
  Schneider, Paglialonga, Oder and Güneysu. The earlier local direct
  trees already preserve share indices. The present results combine
  adjacent registered blocks with a reduced initial product, explicit
  marks and robust PINI at all orders. The search of this project found
  no earlier matching exact costs, comparison boundaries or limit ratios
  for these emitted conversions.
* **Hardware conversions.** Note 02 §§3 and 8 lists Fritzmann et al.'s
  first-order accelerators through X2X. It reports Liu et al.'s HPC
  A2B at order two and width 32 with 14 cycles and 1056 random bits
  through X2X. **D.** The interval tree there has register depth 24
  and 40 words, or 1280 bits. Shahmirzadi and Hutter report adder-free
  B2A at one and four cycles at orders one and two respectively
  (abstract). Norga et al.'s X2X combines the two directions with DOM
  and a word-level NI proof. Assael and Elbaz-Vincent cover first-order
  modular addition and subtraction with glitches and transitions
  (abstract). Zhu et al. report four cycles per direction for specific
  moduli in a relaxed robust model (abstract). Clock cycles in those
  designs and the single-execution depths here have different timing
  assumptions. X2X is a precedent for combining directions. The notes
  give no counterpart to the common two-bit witness attaining all
  three weighted resource minima.
* **Lower bounds.** Note 04 §§5 to 7 reports that the search of this
  project found no earlier proved general register or latency lower
  bound for a masked gadget. Moos, Moradi, Schneider and Standaert give
  a two-cycle multiplication with `(d+1)²+(d+1)` registers and leave
  the smaller-register question open. Gross, Iusupov and Bloem study
  low latency without compression (abstract). The HPC paper describes
  one-cycle refresh with at most `d` extra registers. The degree argument
  in note 04 §6 concerns Boolean AND depth. These results do not imply
  the exchange bounds or the minima for `registeredCosts`. The earlier
  local two-register lower bounds supply the lower half of the new
  width-four result. The notes give no earlier matching capacity
  theorem for either restricted decoder pair.
* **Stage and refresh facts.** The earlier review already has the
  inhabited-output equality, the zero-share argument and examples
  showing the need for the output and row hypotheses. The unrestricted
  depth bound and the full permutation equivalence extend that work.
  I found no earlier equivalent refresh statement in the local notes.

## Improvements

1. Characterize the two-register case over all of `registeredCosts`,
   including dependent register operations and both local views. Closing
   this gap would decide whether the exchange obstructions settle either
   open minimum.
2. Give a clocked execution model for data and mask arrival. Prove a
   schedule with explicit delays and count the storage needed to handle
   consecutive inputs. State the observation model across executions.
3. Keep the two B2A checks within the test time limit by using the
   shared one-bit wire table and the small depth cases. Separate the
   four timing inputs into individually bounded measurements. Retain
   direct program counts and the kernel cost identities as independent
   checks.

## Not examined

I did not repeat the coordinator's build, axiom audit, declaration
comparison or forbidden-construct checks. I did not run every original
test module again. In particular I did not repeat the older
`BooleanTree` depth evaluation. I did not compute any large program
depth directly or construct the wide sixteen-share programs. I did
not examine physical implementations or consult external papers.

## Not done and open points

* **Not proved.** At positive order in the two-share class, the exact
  B2A register minimum for `k ≥ 5` remains between two and three.
  For A2B at `k ≥ 4` it remains between two and
  `min (3*k) (36*ksRounds k)`.
* **Not proved.** Joint attainment of minimum words and depth for every
  `k ≥ 3`, or its impossibility. The review also gives no claim of
  minimum gate count for the common width-two circuit.
* No complete timing series was obtained from `Timed`. The direct
  `RobustRecB2A` elaboration also reached its limit. The separate
  `BitCones` and `DirectCounts` checks completed.

## Sources

* **V.** Local texts read in this session include `README.md`,
  `Masking.lean`, the fourth pass of `docs/directions/P3.md`,
  `docs/reviews/P3.md`, `P3b.md` and `P3c.md`, and “Important helpers”
  in `docs/proofs/REPORT.md`. The library and test modules named in
  the results were checked against their declarations and checks.
  Earlier definitions include `RegisterPair.lean`, `Latency.lean`,
  `Stage.lean`, `MaskedSum.lean`, `RegisteredRefresh.lean` and
  `MaskingTest/Robust/Util.lean`.
* **V.** Local `docs/research/README.md` and the cited sections of
  `01-formal-verification-of-masking.md`, `02-conversion-algorithms.md`,
  `03-security-notions-and-composition.md` and
  `04-lower-bounds-and-complexity.md`. This label applies to the local
  text only.
* **M.** No additional literature claim from memory.
* **D.** The scope examples, exact cancellation and output criteria,
  register threshold, cost substitutions and hardware comparisons in
  this review. The evaluation table identifies the kernel proofs.

## How to check

Run the four review builds separately.

```text
env LEAN_NUM_THREADS=1 timeout 120 lake --fail-fast build MaskingTest.Review.P3d.Stages
env LEAN_NUM_THREADS=1 timeout 120 lake --fail-fast build MaskingTest.Review.P3d.Counts
env LEAN_NUM_THREADS=1 timeout 120 lake --fail-fast build MaskingTest.Review.P3d.Outputs
env LEAN_NUM_THREADS=1 timeout 120 lake --fail-fast build MaskingTest.Review.P3d.Scope
```

For the selected original timings run each command separately.

```text
timeout 65 lake env lean -j1 --profile Masking/Explore/PINIMixed/FourMessage.lean
timeout 65 lake env lean -j1 --profile Masking/Explore/PINIMixed/MaskDirect.lean
timeout 65 lake env lean -j1 --profile Masking/Explore/PINIMixed/ShareRatios.lean
timeout 60 lake env lean -j1 --profile MaskingTest/Explore/PINIMixed/BitCones.lean
timeout 55 lake env lean -j1 --profile MaskingTest/Explore/PINIMixed/DirectCounts.lean
timeout 70 lake env lean -j1 --profile MaskingTest/Explore/PINIMixed/RobustRecB2A.lean
timeout 70 lake env lean -j1 --profile MaskingTest/Explore/PINIMixed/Timed.lean
```

## Deviations from the rules

None.
