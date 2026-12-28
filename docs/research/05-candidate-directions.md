# Possible research directions

Date: 2026-12-27.

This note is a list of candidates. **No direction is selected.**
The list uses the four other notes of this directory. Read them for the sources and the labels.

A statement of the form "the search found no …" means only that the search of 2026-12-27 found nothing.
It is not a proof that the item does not exist.
The Lean 4 work in this area changes each week. Do the search again before you make a claim of priority.

**Corrected:** D marks a derivation of this project. “Checked in Lean” identifies a
kernel proof. Compiled guards check the named cases. The other derivations are on paper.

## 1. Results that this library has now

The search found no earlier machine-checked proof of these items in any proof assistant.

| Item | State in the library |
| --- | --- |
| The two-share Goubin conversions at every width, with correctness, gate counts and order-one probing security. The A2B formula `5 k + 5` assumes `k ≥ 1`. At width zero the count is ten. | Proved |
| The SNI variant of the Goubin B2A with 2 random words | Proved |
| Corrected: BCZ correctness and `(n - 1)`-SNI for `n ≥ 1` and every `k`. The exact gate count includes the outer constant at every share count. | Proved |
| A word-level circuit model in which the same wires carry XOR and addition modulo `2^k` | Complete |
| Cost theorems (gates, random values) adjacent to the security theorems | Proved |
| Five negative statements (a gadget does not have a notion) | Proved |

For comparison: the tools examined the high-order B2A only for `n ≤ 5`, and with the affine property of Goubin as a trusted rule.

These items are **not** new in Lean 4, because cslib-frontier has them in a different model: the ISW multiplication is `t`-SNI for each order; the implications between NI, SNI, and PINI; composition for fixed wiring patterns.

Work that stays for this group: a text that describes the results.

## 2. Project derivations

The mathematics of these items is elementary. The search did not find them as theorems with a proof.

### 2.1 Uniformity and randomness of an SNI refresh

- **Corrected:** Assume `n ≥ 1`, correctness at every input and tape, order `n - 1` SNI and uniform randomness on a finite nonempty space. Every set of `n - 1` output shares is jointly uniform at each fixed input. This gives at least `n - 1` independent uniform random words for XOR shares at width `k ≥ 1` (D, checked in Lean by `refresh_uniform`, `tuple_dvd` and `refresh_words` in [Uniform.lean](../../MaskingTest/Review/X2/Uniform.lean)). At width zero no randomness is needed. The argument over a finite nontrivial abelian group is D on paper in note 04 §2.2.
- **Known.** The search found no published randomness lower bound for a refresh. The bound is tight for two and three Boolean shares. For four shares the bound is three and the best construction found uses four.
- **In the library.** `fullRefresh`, `refreshMasks`, `IsSNI.simulatable_outputs`, `IsUniform`, and the vocabulary `sniComplexity`.
- **Effort.** Small.
- **Risk.** The lemma can be known to specialists without a publication.
- **A harder continuation.** Does a 3-SNI refresh of 4 shares with 3 random elements exist? The answer is not known.

### 2.2 AND gates of a bit-level conversion

- **Corrected:** Use binary AND, binary XOR, NOT and constants at width `k ≥ 1`. Require pointwise correctness. A2B needs two independently variable arithmetic input shares for this argument. Leave them free, zero the other inputs and tape, and XOR the outputs. The top bit of the sum has degree `k` in the packed operands. Thus A2B needs at least `k - 1` ANDs and AND depth `⌈log₂ k⌉` or more. The same bounds hold for Boolean-masked addition with positive input share count (D on paper, note 04 §6).
- **Corrected:** With at least one share per Boolean input, the AND count is at least the multiplicative complexity in the same basis. In [Arithmetic.lean](../../MaskingTest/Review/X2/Arithmetic.lean) the costs of `noShares` and `oneShare` and the degree witness for `topAdd` at width three are checked in Lean (D). The guards evaluate correctness for the boundary examples.
- **Known.** The degree bound (a function of degree `d` needs `d - 1` AND gates) is a known result. A recent paper says that it has a Lean 4 proof of the multiplicative complexity of the addition (see the lower-bound note). The search did not find the transfer to masked circuits as a theorem.
- **In the library.** `HasXorDegreeLE`, `MaskedCircuit.andCount`, the carry and borrow lemmas.
- **Effort.** Medium.
- **Corrected:** For B2A, correctness permits `(x₁ ⊕ x₂, 0)` with zero ANDs. See `linearB2A` in [Arithmetic.lean](../../MaskingTest/Review/X2/Arithmetic.lean) for the cost checked in Lean and the compiled correctness guard at width two. Counting all gates gives an `Ω(k)` bound for both directions with fan-in at most two and at least two input shares (D on paper, note 02 §5).

### 2.3 Exact conditions of facts in common use

**Corrected:** The following results are D, checked in Lean in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean).

- For finitely many input sharings on the full product with all shares observable and `t < nI`, loose NI implies tight NI (`tight_of_loose`). The converse follows from the budget. [Support.lean](../../MaskingTest/Review/X2/Support.lean) proves `Support.infinite_rows` for the infinite case.
- On the full product two simulation supports can be intersected (`intersection`). Finitely many input positions suffice for a least support (`least_support`).
- With a common share count `d` and a finite output family, `(d - 1)`-PINI implies PINI at every natural order (`all_orders`).

For fan-out, [Components.lean](../../MaskingTest/Review/X2/Components.lean) checks the original
two-input ISW gadget, `copies`, `reindex` and share-wise XOR separately.
The two combined claims in note 03 §8(c) are **not proved**.

### 2.4 Randomness of an NI product

- **Corrected:** A pointwise correct `d`-NI product with `d + 1` additive shares per input and output needs at least `⌈d / 2⌉` independent uniform random elements when each random element is observable. The proof covers arbitrary output functions over a finite nontrivial ring (D, checked in Lean by `multiplication_budget` in [Multiplication.lean](../../MaskingTest/Review/X2/Multiplication.lean)).
- Note 04 §1.2 records the affine hypothesis attributed to Proposition 5.6 and the two matrix conditions checked by `both_cross`. The wording of the primary paper remains unverified.

## 3. Open questions

These questions concern the parameter ranges left open by the search and the local proofs.

### 3.1 Does a first-order B2A need randomness?

- **Question.** Does a first-order probing-secure B2A exist that uses no random value, for uniform input sharings?
- **Known.** Goubin B2A uses one random word. The search found no published randomness lower bound for a conversion. Note 04 §4 records an order-one probing-secure AND with no fresh bit.
- **Corrected:** At exactly two bits and two shares, the circuit uses no fresh random bit. Write the shares from low to high as `(a,b)` and `(c,d)`. Compute `v = c ⊕ b`, `u = a ∧ v`, `¬a`, `w = ¬a ∧ b` and `h = u ⊕ w`. Return `(a,h)` and `(c,d)`. The identity `h = b ⊕ (a ∧ c)` gives arithmetic decoding modulo four. The observation is at most one Boolean wire under independent uniform bit sharings.
- In [Conversion.lean](../../MaskingTest/Review/X2/Conversion.lean) the build check for `conversionBody`, the five gates, two ANDs and zero random bits of `conversion`, and the identity for `h` are D, checked in Lean. The two compiled guards evaluate packed correctness and order-one probing security. The larger-width leakage claim is **not proved**.
- **Approach.** An exhaustive search for small `k` with the decidable notions of the library, then a general proof.
- **Risk.** The search space increases quickly with `k`.

### 3.2 The second-order B2A of Hutter and Tunstall

- **Question.** Is the second-order algorithm of Hutter and Tunstall (31 instructions, 5 random words, a cost that does not depend on `k`) second-order probing secure?
- **Known.** The algorithms of the same paper for the order 3 and above have attacks. The search found no attack on the second-order algorithm, and no probing proof of it. These facts come from search results only; examine the primary papers first.
- **Why it is important.** A secure B2A with a cost that is polynomial in the order and independent of `k` is not known. The second-order algorithm is the only part of that claim that is not broken.
- **Approach.** Write the circuit with the builder. Decide the notions for `k = 1` and `k = 2`. Then prove or refute the general statement.
- **Effort.** Small for the check; unknown for the general proof.

### 3.3 A first-order A2B with a cost that does not depend on `k`

- **Question.** In the word model, does a first-order secure A2B exist with a constant number of word operations? Or is a lower bound that increases with `k` provable?
- **Known.** All known algorithms depend on `k` (`5 k + 5`, `O(log k)`, tables). No lower bound is known. A lower bound must use the security property, because an A2B without security is one operation.
- **Effort.** Large. This is the hardest item of the list and the one with the highest value.

### 3.4 PINI for conversion gadgets

- **Question.** What is the correct PINI notion for a gadget whose input sharing and output sharing are in different groups or have different numbers of shares? Are the conversions of this library PINI in that sense?
- **Known.** The search found no such definition. One paper proves PINI for bitsliced conversions with equal share counts. A lemma of Bettale, Coron, and Zeitoun for a gadget with `n + 1` inputs and `n` outputs has a second case that is not a standard clause.
- **In the library.** `IsPINI` is for equal share counts only.
- **Effort.** Medium.

### 3.5 A refresh of 4 shares with 3 random elements

- See Section 2.1. The lower bound is 3. The best known SNI gadget uses 4.

## 4. Extensions of the framework

| Item | What is known | Effort |
| --- | --- | --- |
| A composition theorem for an arbitrary graph of gadgets (NI and SNI with the refresh rule; PINI) over a general share group | No proof assistant has it. The formalizations have fixed patterns, or GF(2) with one gadget set. | Large |
| More conversions: Coron 2017; Coron, Großschädl, Vadnala 2014; the B2A for a prime modulus; the `O(log k)` A2B; the table A2B | No machine-checked proof. The table method of Debraize has a known flaw, which is a possible negative example. | Medium for each |
| Glitches and transitions (robust probing) | In Lean 4 it is a plan of cslib-frontier. In Rocq it exists for GF(2). | Large |
| Conversions in the random probing model | The search found no analysis in the literature. | Large |
| A link to cslib-frontier: a transfer between the counting model of this library and their `PMF` model | Not started. It would let the two libraries use the results of each other. | Medium |

## 5. A recommendation

This section is a recommendation of the assistant that wrote the note. The owner of the project makes the decision.

The items with the best relation of value to effort are:

1. **Section 1** as the base: the results are in the library now.
2. **Sections 2.1 and 2.2** give two lower bounds. The search found no earlier machine-checked lower bound for masking and no published lower bound for a conversion or a refresh.
3. **Section 3.2** or **Section 3.1** as one exploration item: each starts with a finite check that the library can do now.

Section 3.3 has the highest value, but its effort and its risk are large.
