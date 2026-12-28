# Conversions between Boolean masking and arithmetic masking

Date of the search: 2026-12-27.

This note is a map of the conversion algorithms in the probing model, from 2001 to 2026.
"B2A" is the conversion from Boolean masking to arithmetic masking.
"A2B" is the conversion from arithmetic masking to Boolean masking.

## How to read this note

Each item has a label. The label tells how the item was examined.

| Label | Meaning |
| --- | --- |
| **V** | The full text of the source was opened and read. |
| **A** | Only an abstract record of the source was read. |
| **S** | The item was seen in a search result only. |
| **M** | The item comes from memory. It was not confirmed. |
| **D** | The item is a derivation of this project. It is not from a source. |

Limits of the search:

- These hosts refused automated access: the IACR ePrint archive, the TCHES site, the Springer pages, and HAL.
- Thus the full texts of these papers were **not read**: Goubin 2001; Coron 2017; Bettale, Coron, Zeitoun 2018; Hutter, Tunstall; Bronchain, Cassiers 2022; Coron, Gérard, Montoya, Zeitoun 2022.
- Their formulas below come from search results or from later papers that give them. Examine them in the primary source before you use them in a publication.
- The statements of open problems are in our words. Each item gives the location in the source.

Full texts that were read (label V):

- Schneider, Paglialonga, Oder, Güneysu (PKC 2019), "SPOG19".
- Barthe et al. (Eurocrypt 2018), masking of the GLP signature scheme, "BBE+18".
- Gérard, Rossi (CARDIS 2019), masked qTESLA.
- Van Beirendonck, D'Anvers, Verbauwhede (TCHES 2021), "VB21": <https://lirias.kuleuven.be/retrieve/3e1d0d8d-442f-4651-b3d5-8b14078b0bf5>.
- D'Anvers (Eurocrypt 2023), one-hot conversion: <https://lirias.kuleuven.be/retrieve/2fab2cb7-dd57-4b2f-8d6a-7c5821a7ead8>.
- Norga et al., "X2X" (ePrint 2024/114): <https://lirias.kuleuven.be/retrieve/c1a11ee5-bfc0-4088-b7bf-b0cb8b6fe8bb>.
- Gao, Xie, Song, Chen, the verifier HOME: <https://arxiv.org/abs/2006.09171>.
- The README file and one source file of CheckMasks: <https://github.com/coron/checkmasks>.
- Bache, Güneysu (Applied Sciences 2022): <https://www.mdpi.com/2076-3417/12/5/2274>.

Notation: `n` is the number of shares. `t = n - 1` is the order. `k` is the word size in bits.

## 1. Cost model

Unless the text gives a different model, one operation is one word operation on a register of `k` bits: XOR, AND, shift, addition, or subtraction.

- The papers of Coron and his co-authors count one random word as one operation also. (S)
- SPOG19 counts the generation of randomness as unit time. It does not count modular reductions. (V)

The cost model is important. Section 5 shows that "a cost that does not depend on `k`" is a property of the word model.

## 2. Algorithms for software

| # | Paper | Direction | Modulus | Order | Cost | Randomness | Security and method of check | Known flaws | Label |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Goubin (CHES 2001) | B2A | `2^k` | 1 | 7 operations (5 XOR, 2 SUB), for each `k` | 1 word | First order, by hand. The tool HOME accepts it at the order 1. | None | V through Gao et al.; S for the abstract |
| 2 | Goubin (CHES 2001) | A2B | `2^k` | 1 | `5 k + 5` operations for `k ≥ 1` | 1 word (S) | As row 1. HOME accepts it at the order 1 (V). | None | S |
| 3 | Coron, Tchulkine (CHES 2003) | A2B | `2^k`, tables | 1 | One pass over chunks; two tables | — | First order, by hand | A correctness error: the carry mask is too short. Debraize corrected it. | V through VB21 |
| 4 | Neiße, Pulkus (CHES 2004) | A2B | `2^k`, tables | 1 | A table variant | — | First order | — | V through VB21 |
| 5 | Debraize (CHES 2012) | A2B | `2^k`, tables | 1 | A corrected method, an improved method with one table, and a new method with a Boolean-masked carry bit | — | First order (claim), by hand | The new method is not secure: an intermediate value does not have a uniform mask. VB21 measured the leak. | V through VB21 |
| 6 | Vadnala, Großschädl (SPACE 2013) | both | `2^k`, tables | 2 | Table method | — | Second order. These are the first second-order conversions. | — | S |
| 7 | Karroumi, Richard, Joye (COSADE 2014) | addition on Boolean shares | `2^k` | 1 | Linear in `k` | — | First order | — | M |
| 8 | Coron, Großschädl, Vadnala (CHES 2014), "CGV14" | both | `2^k` | each `n` | A2B: `O(n^2 k)`. B2A uses random arithmetic shares, A2B, a secure addition, and a full XOR: `O(n^2 k)`. | `O(n^2 k)` | Probing security, by hand. The first proofs need `n ≥ 2 t + 1` (S). HOME accepts the order 1 for the two directions and the order 3 for B2A (V). | None | V through SPOG19; S for the abstract |
| 9 | Coron, Großschädl, Tibouchi, Vadnala (FSE 2015), "CGTV15" | A2B and secure addition | `2^k` | 1 | `O(log k)` with a Kogge-Stone adder | 3 words (S) | First order, by hand. HOME accepts it (V). | None | S; <https://eprint.iacr.org/2014/891> |
| 10 | Vadnala, Großschädl (COSADE 2015) | both | `2^k`, tables | 2 | 3 shares in place of 5 | — | Second order | — | S |
| 11 | Hutter, Tunstall (ePrint 2016/1023; JCEN 2019) | B2A | `2^k` | each order (claim) | Order 2: 31 instructions. Order 3: 74 instructions. The claim is a cost quadratic in the order for each `k`. | 5 words at the order 2 | No probing proof in the first version | Coron 2017 gives an attack of order 3 on the order-3 algorithm, and an attack of order 4 for each `t ≥ 4`. Bettale et al. give an attack of order 3 on a later revision. No attack on the order-2 algorithm is known. | S |
| 12 | Coron (CHES 2017) | B2A | `2^k` | `n ≥ 2` | Corrected: `14 * 2^n - 12 n - 21` operations for `n ≥ 2`, for each `k` | Not confirmed | `t`-SNI for `n ≥ t + 1`, by hand. CheckMasks does a generic check of `t`-SNI (V). HOME accepts the order 1. | None | S for the formula. See §6 for the Lean recurrence. <https://eprint.iacr.org/2017/252> |
| 13 | Bettale, Coron, Zeitoun (TCHES 2018), "BCZ18" | B2A | `2^k` | `n ≥ 1` | `10 * 2^n - 6 n - 13` operations, for each `k` | Corrected: `R_n = n + 2 R_(n-1)` for `n ≥ 2` (S). With `R_1 = 0`, `R_n = 3 * 2^(n-1) - n - 2` for `n ≥ 1` (D, checked in Lean by `bczRand_closed` and the `bczB2A_randCount` example in [Derivations.lean](../../MaskingTest/Review/X2/Derivations.lean#L15)). | `(n - 1)`-SNI, by hand. CheckMasks does a generic check (V). HOME accepts the orders 1 to 4 (V). | None | S, <https://eprint.iacr.org/2018/328> |
| 14 | BBE+18 (Eurocrypt 2018) | both | each `p` with `2^w > 2 p` | each order | A secure addition modulo `p` from a Kogge-Stone adder. The simple A2B is cubic in the order. | — | The adders are `d`-NI (made with the tool maskComp). The A2B is `d`-SNI (Lemma 4, by hand). | None | V |
| 15 | Migliore et al. (ACNS 2019); Gérard, Rossi (CARDIS 2019) | both | A prime replaced by `2^k` | each order | A modulus `2^k` makes the expensive masked steps 7 to 9 times faster | — | Composition of NI and SNI gadgets | — | V through Gérard, Rossi |
| 16 | SPOG19 (PKC 2019), quadratic variant | both | prime `q` | each order | `O(n^2 log k)` | — | `t`-SNI with `n = t + 1`, by hand | None | V |
| 17 | SPOG19, the new `SecB2A_q` | B2A | each `q`, also `2^k` | each order | `9 k n^2 / 2 + 5 k n / 2 - 2 n - 3 k`, thus `O(n^2 k)` | `O(k n^2)` words of `⌈log2 q⌉` bits | `t`-SNI, by hand. HOME accepts the orders 2 to 5. | None | V |
| 18 | Bos et al. (TCHES 2021) | both | `q = 3329` | each order | Masked Kyber | — | Probing security. The tool scVerif examined a detailed leakage model. | — | A |
| 19 | VB21 (TCHES 2021) | A2B | `2^k`, tables | 1 | Two corrections for the method of Debraize | — | An analysis by hand and a leakage test with 100 000 traces | — | V |
| 20 | Coron, Gérard, Montoya, Zeitoun (TCHES 2022, issue 2) | both | `2^k` and `q`, tables | each order | B2A modulo `q` for one bit: `O(n^2)`. A2B modulo `2^k`: `O(n^2 k)`. | High (see row 22) | Probing security, by hand | None | S; <https://eprint.iacr.org/2021/1314> |
| 21 | Bronchain, Cassiers (TCHES 2022, issue 4) | both and secure addition | `2^k` and prime `p` | each order | Bitsliced gadgets | — | **All gadgets are PINI.** | A later analysis with the tool PROLEAD_SW found weak points in the code. The repository has the corrections. | S and A; <https://eprint.iacr.org/2022/158> |
| 22 | D'Anvers (Eurocrypt 2023) | A2B | `2^k`; prime `q` as in Fritzmann et al. | each order | Clock cycles at the orders 2 and 3 for 32 bits: 1 337 and 1 814 (one-hot); 2 027 and 3 167 (CGV14); 52 779 and 105 613 (row 20) | Random 32-bit words at the orders 2 and 3: 96 and 192 (one-hot); 99 and 198 (CGV14); 832 and 1 728 (row 20) | `(S - 1)`-SNI, by hand (Theorems 1 and 2) | None | V |
| 23 | Coron, Gérard, Trannoy, Zeitoun (TCHES 2023, issue 4); with Lepoint (TCHES 2024, issue 4) | B2A | each `q` | each order | The cost does not depend on the input size or on `q`. The algorithm uses BCZ18 modulo `2^k`, then a shift and a change of modulus. Thus the cost is exponential in `n`. (S) | — | `t`-probing security, by hand | None | A and S; <https://eprint.iacr.org/2023/896> |
| 24 | Wang et al. (IET Information Security 2024) | addition on Boolean shares | `2^w` | each order | A multiplication with a pseudo-random generator | Less than one half of the random bits of the 2020 construction | — | — | A |

## 3. Gadgets for hardware and for glitches

| # | Paper | Gadget | Modulus | Order | Cost | Model and method of check | Label |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Schneider, Moradi, Güneysu (ACNS 2015) | Masked adders | `2^k` | 1, 2 | Adders as threshold implementations | Threshold implementation | S |
| 2 | Fritzmann et al. (TCHES 2022, issue 1) | A2B and B2A accelerators | `2^k`, prime | 1 | — | First order | V through X2X |
| 3 | Bache, Güneysu (Applied Sciences 2022) | Kogge-Stone, Sklansky, and Brent-Kung adders | `2^n` | each order | Random bits with HPC2 gadgets. Kogge-Stone: `d (d + 1) ((n - 1)(log n - 1) + 1)`. Brent-Kung: `d (d + 1) (3 n - 4 log n - 1)`. | PINI with glitches (HPC2), with a pipeline | V |
| 4 | Liu et al. (TCHES 2024, issue 2) | A2B | `2^k` | each order | Second order, 32 bits: 14 clock cycles and 1 056 random bits | A proof for each order; PINI with HPC gadgets; a leakage test | A; numbers through X2X (V) |
| 5 | Assael, Elbaz-Vincent (IACR Communications in Cryptology 2024) | Modular addition and subtraction | each modulus | 1 | Small area | Probing security with glitches and transitions, with a formal proof | A |
| 6 | Shahmirzadi, Hutter (IACR Communications in Cryptology 2024) | B2A without adders | `2^k`, then each `q` | 1, 2 | Order 1: one clock cycle. Order 2: 4 clock cycles. The two do not depend on `k`. | PINI with glitches, examined with a tool; a leakage test | A |
| 7 | Norga et al., X2X (ePrint 2024/114) | A2B and B2A in one design | `2^k`, prime | each order (built for 1 and 2) | For `k = 13` at the order 1: 140 random bits (`2^k`), 255 random bits (`q`) | `t`-NI at the word level, by hand (Theorems 1 to 3). DOM gates. Not PINI by design. A leakage test. | V |
| 8 | Zhu et al. (TCHES 2027, issue 1, published in December 2026) | A2B and B2A | The moduli of ML-KEM and ML-DSA | 1 | 4 clock cycles for each | PINI in a "robust but relaxed" probing model; a leakage test and the tool PROLEAD | A |

## 4. Verification of conversions with tools

| Tool | What the tool examined | Label |
| --- | --- | --- |
| CheckMasks (Coron, ACNS 2018; Common Lisp) | A generic verification of `t`-SNI for the B2A algorithms of Coron 2017 and of BCZ18. The README does not give the largest `n`. | V |
| HOME (Gao et al.) | Probing security of order `d` only, not NI or SNI. Goubin B2A and A2B (order 1); CGV14 A2B and B2A (order 1) and B2A (order 3); CGTV15 A2B (order 1); Coron 2017 B2A (order 1); BCZ18 B2A (orders 1 to 4); SPOG19 B2A (orders 2 to 5). All are accepted. | V |
| maskComp | The secure adders of BBE+18, `d`-NI | V |
| scVerif | The masked Kyber of Bos et al. | A |
| An extension of Coco (Gigerl, Primas, Mangard, ACNS 2023) | A2B and B2A with glitches and transitions, for hardware and software | S |
| Lean 4 with Mathlib (Iskander, Kirah, arXiv 2604.20793 and 2604.24670) | Arithmetic masking over `Z_q` for NTT butterflies and Barrett reduction, first order. **No conversions.** | A |

**The search found no machine-checked proof in a proof assistant for a B2A or A2B gadget.**

One related item: the GitHub account of Coron has a public repository `lean-proofs` with one directory `masking-uov`. The search could not read its contents. <https://github.com/coron/lean-proofs>

## 5. Dependence on the word size `k`

B2A algorithms with a cost that does not depend on `k`, in the word model:

- Goubin 2001 at the order 1 (7 operations).
- Hutter, Tunstall: only the algorithm of order 2 has no known attack. (S)
- Coron 2017 and BCZ18 for each order, with `O(2^n)` operations.
- Coron et al. 2023 and 2024 modulo each `q`, which use BCZ18. (S)
- The hardware gadgets of Shahmirzadi and Hutter at the orders 1 and 2. (A)

**A2B algorithms with a cost that does not depend on `k`: none found.**
Each A2B algorithm in the tables depends on `k`: `5 k + 5`, tables over chunks, `O(log k)`, `O(n^2 k)`, or `O(n^2 log k)`.

**A lower bound or an impossibility proof: none found.**
No paper that was read proves that an A2B algorithm must depend on `k`.
No paper that was read gives this as an open problem in clear words.
One search result says that the paper of Goubin mentions a better A2B as possible future work. The search could not open the paper. (S, low confidence)

### Bit gates and word operations (D)

**Corrected:** A conversion may pass through an input share. Output count alone gives no gate bound.
At width one, both Goubin B2A outputs equal their respective inputs.
At width two, bit zero of a sum depends only on the two low bits.
Both statements are checked in Lean by `one_bit_output` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean)
and the `getLsbD 0` example in [Arithmetic.lean](../../MaskingTest/Review/X2/Arithmetic.lean#L35).

**Corrected:** Both directions need `Ω(k)` bit gates for at least two independently variable
input shares and fan-in at most two. Assume correctness for every input tuple and tape.
The following arguments use positive width. AND counts and AND depth use binary AND,
binary XOR, NOT and constants.

- **A2B.** Leave two arithmetic words free and set all other input shares and random bits to zero.
  XOR the output shares. The result computes the sum of the free words modulo `2^k`.
  Its top bit has degree `k` in the two packed operands. XOR decoding uses no ANDs.
  The degree bound in [note 04, §6](04-lower-bounds-and-complexity.md#6-arguments-with-the-algebraic-degree-and-with-linear-algebra)
  gives at least `k - 1` ANDs and AND depth at least `⌈log₂ k⌉` in the stated basis.
  Each binary Boolean function can be written with at most one AND and affine operations.
  Thus any basis of fan-in at most two needs at least `k - 1` gates.
  A single arithmetic share can pass through unchanged.
- **B2A.** Fix the tape. For any two of the `m ≥ 2` XOR shares, leave bit `i < k - 1`
  free in each and zero all other bits. The decoded target is `2^i (u ⊕ v)`.
  Its mixed difference at `(1,1), (1,0), (0,1), (0,0)` with signs `+, −, −, +`
  is `−2^(i+1)`, nonzero modulo `2^k`. If `u` fed no gate, its direct copies in the
  arithmetic outputs would contribute a fixed multiple of `u`. The mixed difference
  would vanish. Thus all `m(k - 1)` low input bits must feed gates. Two pins per gate
  give at least `⌈m(k - 1)/2⌉` gates.
- **AND count for B2A.** The correct output `(x₁ ⊕ x₂, 0)` uses zero ANDs.
  Arithmetic decoding can itself require ANDs. Correctness alone permits this output.
- **Goubin's specific function.** For `(x ⊕ r) - r` the borrow satisfies
  `b_(i+1) = x_i r_i ⊕ (1 ⊕ x_i) b_i` with `b_0 = 0`.
  Bit `i` is `x_i ⊕ b_i` (`borrow_xor_self_succ`, `getLsbD_goubinPhi`).
  The top bit has degree one at width one. At larger widths the unique term
  `x₀ r₀ ∏_{1 ≤ i ≤ k−2} x_i` gives degree `k` in the packed pair. The same AND count
  and depth bounds apply to this function. For fixed `x` it is affine in `r`.

The general bounds are derivations on paper ([X2, §§4, 5 and 15](../reviews/X2.md)).
In [Arithmetic.lean](../../MaskingTest/Review/X2/Arithmetic.lean), the degree witnesses
for `topAdd` and `topPhi` at width three and the costs of `oneShare` and `linearB2A`
are checked in Lean. Compiled guards check decoding for the two-bit examples.

## 6. Exponential cost and polynomial cost in `n`

- Polynomial in `n`, dependent on `k`: CGV14 with `O(n^2 k)`; with a Kogge-Stone adder `O(n^2 log k)`; SPOG19 `SecB2A_q` with `O(n^2 k)`. (V)
- Independent of `k`, exponential in `n`: Coron 2017 and BCZ18. (S)
- **Polynomial in `n` and independent of `k`: no secure algorithm found.** Hutter and Tunstall make this claim (S). Coron 2017 and BCZ18 give attacks from the order 3 (S). The search could not find out if the journal version is different from the attacked revision.
- Open-problem statements: the search found no explicit statement of this question. Two near statements: BBE+18 (Section 5) says that the technique of Coron 2017 is exponential in the order and thus not applicable for masking at each order (V). SPOG19 (Section 2.3) says the same of BCZ18 (V).
- Lower bounds: none found.

**Corrected:** The numerical comparisons are `bczOps n ≤ coronOps n`
for `n ≥ 3` and `bczRand n ≤ coronRand n` for `n ≥ 2`. At two shares the operation
counts are 15 and 11 and both random counts are 2 (D, checked in Lean).
[HighOrderB2A.lean](../../Masking/Gadgets/HighOrderB2A.lean) proves the comparisons
`bczOps_le_coronOps` and `bczRand_le_coronRand`. Its closed forms for Coron start at
two shares. See `conversion_base` in [Costs.lean](../../MaskingTest/Review/X1/Costs.lean)
for the two-share counts. The correspondence of `coronRand` with the paper remains unconfirmed.

## 7. Randomness

- B2A at the order 1: 1 random word (Goubin) (V). The SNI base case in CheckMasks (`goubin-sni`) uses 2 random words (V).
- A2B at the order 1: 1 word (Goubin); 3 words (CGTV15). (S)
- B2A at a high order, independent of `k`: the recurrence of BCZ18 in row 13.
- B2A at a high order, polynomial: SPOG19, `O(k n^2)` words. (V)
- A2B at a high order: the measured numbers in row 22. (V)
- Work that decreases randomness: masked addition with a pseudo-random generator (Wang et al. 2024) (A); reuse of randomness in first-order hardware (Zhu et al. 2026) (A); X2X decreases new randomness by up to 62 % compared with designs that use HPC gadgets (V).
- **Lower bounds for the randomness of a conversion: none found.**

## 8. Stronger notions for conversions

- PINI in software: Bronchain, Cassiers 2022, all gadgets. (S, A)
- PINI with glitches in hardware: the adders of Bache and Güneysu (V); Liu et al. 2024 (S); the B2A of Shahmirzadi and Hutter (A); Zhu et al. 2026 (A).
- Robust probing without PINI: X2X (V); Assael, Elbaz-Vincent (A).
- **Random probing model: the search found no conversion gadget with an analysis in this model.**
- Machine-checked proofs in a proof assistant: none found for a conversion gadget.
- Attacks outside the probing model: a fault attack on the carry chain of the A2B in a masked Kyber (arXiv 2401.14098) (A).

## 9. Special moduli

- A prime `q` through a Boolean adder modulo `q`: BBE+18 (V); SPOG19 (V); the variants of Bronchain and Cassiers (S); X2X (V).
- A bitwise B2A for each `q`: SPOG19 `SecB2A_q`, which uses `x1 ⊕ x2 = x1 + x2 - 2 x1 x2`. (V)
- A change of the modulus to `2^k` first: Migliore et al.; Gérard, Rossi. (V)
- Tables: Coron, Gérard, Montoya, Zeitoun (S); the one-hot method (V).
- A B2A for a prime `q` with a cost that does not depend on `k`: SPOG19 (footnote 2) says that the authors found no adaptation of BCZ18 that works (V). Coron et al. 2023 later give a B2A modulo each `q` with a cost that does not depend on the input size or on `q` (S).
- Mersenne primes and pseudo-Mersenne primes: the search found no paper that is specific to these moduli.

## 10. Items from 2023 to 2026

- D'Anvers, one-hot conversion (Eurocrypt 2023).
- Coron et al.: NTRU (TCHES 2023, issue 2); Dilithium gadgets (TCHES 2023, issue 4); masking of a vector and rejection sampling (TCHES 2024, issue 4).
- Azouaoui et al., Dilithium (TCHES 2023, issue 4).
- Gigerl, Primas, Mangard (ACNS 2023).
- Liu et al. (TCHES 2024, issue 2).
- Assael, Elbaz-Vincent (IACR Communications in Cryptology 2024).
- Shahmirzadi, Hutter (IACR Communications in Cryptology 2024).
- X2X (ePrint 2024/114).
- Zhu et al. (TCHES 2027, issue 1).
- Iskander, Kirah, the Lean 4 preprints (2026). See the note on formal verification.

## 11. Open problems that the papers give

The items are in our words. Each item gives the location in the source.

1. An adaptation of the BCZ18 algorithm (cost independent of `k`) to other moduli. The authors of SPOG19 found none. — SPOG19, footnote 2. (V)
2. An adaptation of the quadratic CGV14 conversion to a modulus `p`. More automated verification and synthesis for lattice masking, where the scale is the problem. — BBE+18, Section 5. (V)
3. The one-hot method for B2A and for a first-order comparison; less randomness for the one-hot conversion. — D'Anvers, Section 8. (V)
4. Reuse of random masks; machine-assisted verification of the implementation. — X2X, Section 6. (V)
5. Adder designs without a pipeline. — Bache, Güneysu. (V)
6. Possibly an A2B that does not depend on `k`. — Goubin 2001. (S, the words are not confirmed)

## 12. Corrections to common summaries

- The first second-order conversions are those of Vadnala and Großschädl 2013 (tables). CGV14 is the first for each order. (S)
- The first CGV14 proofs need `n ≥ 2 t + 1` shares (S). SPOG19 later proves `t`-SNI with `n = t + 1` for the adapted quadratic A2B (V).
- The method of Coron and Tchulkine has a correctness error. The new method of Debraize has a security flaw. (V)
- SPOG19 has two B2A algorithms with different costs (rows 16 and 17). (V)
- Bronchain and Cassiers prove PINI, not only SNI. (S)

## 13. Items that the search could not confirm

Examine these items in the primary sources:

- Whether BCZ18 states the closed form of the randomness count derived in row 13.
- The randomness count of Coron 2017.
- The exact operation count of CGTV15.
- The largest `n` in the CheckMasks runs.
- The cost tables of Bronchain and Cassiers.
- The words of an open problem in Goubin 2001, Coron 2017, or BCZ18.

## 14. Relation to this framework

The library has these conversion gadgets as circuits: `goubinB2A`, `goubinA2B`, `goubinSNI`, and `bczB2A`.
It has the cost functions `bczOps`, `bczRand`, `coronOps`, and `coronRand`.

**Corrected:** The two-share Goubin circuits have order-one
probing security at every width. The refreshed variant has order-one SNI.
The A2B circuit uses `10 + 5 * (k - 1)` word gates with natural subtraction
(`bodyA2B_run`). For `k ≥ 1` this is `5 * k + 5` (`goubinA2B_size`).
The BCZ circuit preserves the secret and has order `n - 1` SNI for `n ≥ 1`
(D, checked in Lean in [Goubin.lean](../../Masking/Gadgets/Goubin.lean) and
[HighOrderB2A.lean](../../Masking/Gadgets/HighOrderB2A.lean)).

The BCZ circuit has `bczGates n + 1` gates including the outer constant.
`bczGates_le_bczOps` compares only the recursive call with `bczOps`.
At one share the circuit has two gates and the operation count is one.
At `n ≥ 2` the size plus all declared random words is strictly below `bczOps n`
(D, checked in Lean by `bcz_gap_step` and `bcz_charged_lt` in [Costs.lean](../../MaskingTest/Review/X1/Costs.lean)).
The remaining charges in the paper's model are unverified.

[Security.lean](../../MaskingTest/Security.lean) contains separate compiled evaluations.
They include order-one NI for Goubin B2A at width one and SNI tests at orders one and two
for BCZ with two shares and width two.
