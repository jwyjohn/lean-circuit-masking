# Possible research directions

Date: 2026-12-27.

This note is a list of candidates. **No direction is selected.**
The list uses the four other notes of this directory. Read them for the sources and the labels.

A statement of the form "the search found no …" means only that the search of 2026-12-27 found nothing.
It is not a proof that the item does not exist.
The Lean 4 work in this area changes each week. Do the search again before you make a claim of priority.

The label **D** shows a derivation of this project. A derivation with this label was examined by hand only. It is not machine-checked.

## 1. Results that this library has now

The search found no earlier machine-checked proof of these items in any proof assistant.

| Item | State in the library |
| --- | --- |
| The first-order conversions of Goubin (B2A and A2B) for each word size `k`: correctness, exact gate counts, first-order probing security | Proved |
| The SNI variant of the Goubin B2A with 2 random words | Proved |
| The high-order B2A of Bettale, Coron, and Zeitoun: correctness and `(n - 1)`-SNI for each `n` and each `k`, with an exact gate count | Proved |
| A word-level circuit model in which the same wires carry XOR and addition modulo `2^k` | Complete |
| Cost theorems (gates, random values) adjacent to the security theorems | Proved |
| Five negative statements (a gadget does not have a notion) | No proof yet |

For comparison: the tools examined the high-order B2A only for `n ≤ 5`, and with the affine property of Goubin as a trusted rule.

These items are **not** new in Lean 4, because cslib-frontier has them in a different model: the ISW multiplication is `t`-SNI for each order; the implications between NI, SNI, and PINI; composition for fixed wiring patterns.

Work that stays for this group: the five negative statements, and a text that describes the results.

## 2. Small theorems that look new

The mathematics of these items is elementary. The search did not find them as theorems with a proof.

### 2.1 Uniformity and randomness of an SNI refresh

- **Statement (D).** A correct `(n - 1)`-SNI refresh of `n` shares over a finite abelian group is uniform: each `n - 1` output shares are uniform. Thus the refresh needs at least `n - 1` random elements of the group.
- **Known.** The literature has no lower bound for the randomness of a refresh. The bound is tight for 2 and 3 shares. For 4 shares the bound is 3 and the best known gadget uses 4.
- **In the library.** `fullRefresh`, `refreshMasks`, `IsSNI.simulatable_outputs`, `IsUniform`, and the vocabulary `sniComplexity`.
- **Effort.** Small.
- **Risk.** The lemma can be known to specialists without a publication.
- **A harder continuation.** Does a 3-SNI refresh of 4 shares with 3 random elements exist? The answer is not known.

### 2.2 AND gates of a bit-level conversion

- **Statement (D).** A bit-level conversion from arithmetic masking to Boolean masking for `k`-bit words has at least `k - 1` AND gates. The same holds for an addition with Boolean masking. The argument uses correctness only: set the random bits to 0 and combine the output shares with XOR gates; the result computes an addition, and the top bit of an addition has the algebraic degree `k`.
- **A general form (D).** The number of non-linear gates of a Boolean-masked circuit is at least the multiplicative complexity of the function.
- **Known.** The degree bound (a function of degree `d` needs `d - 1` AND gates) is a known result. A recent paper says that it has a Lean 4 proof of the multiplicative complexity of the addition (see the lower-bound note). The search did not find the transfer to masked circuits as a theorem.
- **In the library.** `HasXorDegreeLE`, `MaskedCircuit.andCount`, the carry and borrow lemmas.
- **Effort.** Medium.
- **Note.** The same argument does not work for B2A. The map `A1 = x1 ⊕ x2`, `A2 = 0` is correct and has no AND gate. A lower bound for B2A must use the security property.

### 2.3 Exact conditions of facts in common use

- The equivalence of NI and tight NI, with its two conditions (`t < n`; probe-able inputs) and the counterexample.
- The intersection lemma for simulation sets, and the fact that it needs the product domain.
- `(d - 1)`-PINI gives `t`-PINI for each `t`.
- Two minimal instances for "NI is not closed under composition with fan-out" (see the note on security notions, Section 8).
- **Effort.** Small for each item. **Value.** These items make the framework a reference; each alone is a small result.

### 2.4 A first machine-checked randomness lower bound from the literature

- **Statement.** Proposition 5.6 of Belaïd et al. (Crypto 2017): a `d`-NI multiplication gadget whose outputs are affine in the products needs at least `⌈d / 2⌉` random elements. The proof on paper has approximately ten lines.
- **Known.** The search found no machine-checked lower bound for masking at all.
- **Effort.** Medium: the condition on the form of the gadget needs a model.

## 3. Open questions

The answer to each of these questions is not known. Each can give a construction or a lower bound.

### 3.1 Does a first-order B2A need randomness?

- **Question.** Does a first-order probing-secure B2A exist that uses no random value, for uniform input sharings?
- **Known.** The B2A of Goubin uses one random word. The literature has no lower bound for the randomness of a conversion. For the AND gadget, a first-order secure version with no random bit exists (Biryukov et al.), which was not expected.
- **An observation (D).** For `k = 2` at the bit level, the answer is "yes". Let `(x1, x2)` be the input shares. Set `A2 = x2`, and set the bits of `A1` to `a_0 = x1_0` and `a_1 = (x1_0 ∧ (x2_0 ⊕ x1_1)) ⊕ (¬x1_0 ∧ x1_1)`. Then `a_1 = x1_1 ⊕ (x1_0 ∧ x2_0)`, and `A1 + A2 = x1 ⊕ x2` modulo 4. Each wire is independent of the secret, because the high bit `x1_1` is a mask for the carry. An evaluation on all inputs confirms the correctness and the independence of each wire for `k = 2`; this evaluation is not a part of the library. For a larger `k` the direct extension of this idea leaks, and the question is open.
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
2. **Sections 2.1 and 2.2**: two lower bounds with elementary proofs. The search found no machine-checked lower bound for masking, and no lower bound at all for a conversion or for a refresh.
3. **Section 3.2** or **Section 3.1** as one exploration item: each starts with a finite check that the library can do now.

Section 3.3 has the highest value, but its effort and its risk are large.
