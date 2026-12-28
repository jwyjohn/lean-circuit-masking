# Lower bounds and complexity results for masked circuits

Date of the search: 2026-12-27.

This note lists the known complexity results for circuits that are secure in the probing model.
It covers randomness, gates, multiplications, shares, registers, and latency.
It also lists the lower bounds that we did not find in the literature.

## How to read this note

Each item has a label. The label tells how the item was examined.

| Label | Meaning |
| --- | --- |
| **V** | The text of the source was opened and read. |
| **A** | Only the abstract page of the source was read. |
| **S** | The item was seen in a search result only. |
| **M** | The item comes from memory. It was not confirmed. |
| **D** | The item is a derivation of this project. It is not from a source. |

Limits of the search:

- The PDF files of the IACR ePrint archive and the Springer pages refused automated access.
  The search used abstract pages, HAL, TCHES, arXiv, author pages, and theses.
- The Eurocrypt 2016 paper of Belaïd et al. was read through the thesis of Thillard. Chapter 4 of the thesis contains the paper. The theorem numbers below are the numbers of the thesis.
- The full texts of these papers were not read: Faust, Paglialonga, Schneider 2017; Goyal, Ishai, Song 2022; Bordes, Karpman 2021; Belaïd, Normand, Rivain 2026.

Notation: `d` or `t` is the number of probes (the order). `n = d + 1` is the number of shares, unless the text gives a different value. `R` is the number of random field elements.

## 1. Randomness of a private multiplication

### 1.1 Belaïd, Benhamouda, Passelègue, Prouff, Thillard, Vergnaud (Eurocrypt 2016) — V

Model:

- The field is `F2`. The sharing is additive with `d + 1` shares.
- A *`d`-compression algorithm* gets the `(d + 1)^2` products `a_i * b_j`. It uses XOR gates and `R` uniform bits only. It gives `d + 1` output shares.
- Each wire is a possible probe. The security notion is `d`-privacy (the notion of Ishai, Sahai, and Wagner).
- A multiplication that uses a compression algorithm is `d`-private if and only if the compression algorithm is `d`-private (Proposition 4.2.6).

Algebraic characterisation (Theorem 4.3.1):
each probe has the form `aᵀ M_p b + s_pᵀ r`.
The algorithm is `d`-private if and only if no set of at most `d` probes has a sum `aᵀ M b` without a random part, such that the all-ones vector is in the row space or in the column space of `M`.

Lower bounds:

- Theorem 4.4.3: `R ≥ d` for `d ≥ 2`.
- Theorem 4.4.4: `R ≥ d + 1` for `d ≥ 3`.
- The paper gives no bound for `d = 1`.

The proof is elementary:

1. A splitting lemma (4.4.1): if `M0 + M1` is the all-ones matrix, then one of `M0`, `M1`, `M0ᵀ`, `M1ᵀ` has the all-ones vector in its image. The proof is an induction on the size.
2. Lemma 4.4.2: two probe sets of size at most `d`, each with a sum without random bits, whose sums add to `a * b`, give an attack.
3. For `R = d - 1`: the matrix "output `c_j` depends on `r_i`" has `d - 1` rows and `d` columns. It has a kernel vector `w` that is not zero. The outputs that `w` selects, and the other outputs, are the two sets.
4. The bound `d + 1` uses a case analysis with four steps (approximately one page).

Upper bounds:

- Theorem 4.4.6: `R = O(d log d)` is sufficient for a large `d`. The proof uses the probabilistic method. It gives no construction.
- An explicit generic construction uses `⌊d^2 / 4⌋ + d` bits. The ISW multiplication uses `d (d + 1) / 2` bits.
- For `d = 2, 3, 4` the constructions use `2, 4, 5` bits. These values are equal to the lower bounds. A tool of Barthe et al. examined them.
- The new constructions are `d`-NI. They are not `d`-SNI (Section 4.7).

Sources: <https://eprint.iacr.org/2016/211>, <https://inria.hal.science/tel-01415754>.

### 1.2 The same authors, "Private Multiplication over Finite Fields" (Crypto 2017) — V

Model: arithmetic circuits over `F_q` with addition gates, multiplication gates, and gates that multiply by a constant.
The notions are `d`-NI and `d`-SNI.
The converse direction of the characterisation (Theorem 3.5) needs `q > d + 1`.

| Algorithm | Security | Bilinear multiplications | Multiplications by a constant | Random elements |
| --- | --- | --- | --- | --- |
| ISW | `d`-SNI | `(d + 1)^2` | `0` | `d (d + 1) / 2` |
| Algorithm 4 | `d`-SNI | `2 d + 1` | `2 d^2` | `2 d^2 + d (d - 1) / 2` |
| Algorithm 5 | `d`-NI | `(d + 1)^2` | `d (d + 1)` | `d` |

- The two new algorithms need a matrix `γ` with a linear-algebra condition.
- The paper proves that the matrix exists for a large field. The proof uses the probabilistic method.
- Explicit matrices: `d = 2` for Algorithm 4; `d = 2` and `d = 3` for Algorithm 5.

The search reports Proposition 5.6 under Condition 5.2 (V). Each output share is
affine in the products `a_i * b_j` and in the shares, with coefficients that may
depend on the random values. The review did not verify the exact wording of
Lemma 5.5 or Proposition 5.6 in the primary paper.

**Corrected:** A pointwise correct `d`-NI product of two additive sharings with
`d + 1` shares per input and output needs `R ≥ ⌈d / 2⌉` independent uniform elements
when each random element is observable. The bound includes `d = 0`. The independent
proof works over any finite nontrivial ring for arbitrary output functions
(D, checked in Lean by `multiplication_budget` in [Multiplication.lean](../../MaskingTest/Review/X2/Multiplication.lean)).
If `R < ⌈d / 2⌉`, splitting the output positions as evenly as possible gives
two sets. Each set together with the random elements fits the budget `d`.

**Corrected:** For two rectangular matrices with `M + N` entrywise one, let
`Row(M)` mean every row has a nonzero entry. Define `Col(M)` similarly.
Both `Row(M) ∨ Col(N)` and `Col(M) ∨ Row(N)` hold. Requiring one matrix to satisfy
both conditions is too strong. The matrices with rows `(1,1), (0,0)` and
`(0,0), (1,1)` over `F₂` each have a zero row (D, checked in Lean by `both_cross`
and the `stripe` example in [Multiplication.lean](../../MaskingTest/Review/X2/Multiplication.lean)).

Notes:

- For `d = 1` the bound is `R ≥ 1` for the NI products above.
- Algorithm 5 uses `d` random elements. This is less than the bound `d + 1` of the 2016 paper. The authors say that the 2016 bound is valid over `F2` only.
- For `d`-NI over a large field, the randomness is `Θ(d)`. A gap stays between `⌈d / 2⌉` and `d`.

Source: <https://perso.ens-lyon.fr/alain.passelegue/publications/bbpptv17.pdf>.

### 1.3 Later work on one gadget

| Paper | Result | Label |
| --- | --- | --- |
| Karpman, Roche (Asiacrypt 2018) | Explicit matrices for Algorithm 4 and Algorithm 5 over small fields `F_(2^k)`, for `d = 3` to `d = 6`. <https://arxiv.org/abs/1805.08532> | V |
| Barthe, Dupressoir, Faust, Grégoire, Standaert, Strub (Eurocrypt 2017) | A parallel multiplication over `F2` with `n` shares and `n ⌈(n - 1) / 4⌉` bits. A tool examined probing security for `n ≤ 7`. With one more parallel refresh the gadget is `(n - 1)`-SNI for `n = 4` to `8` (tool). <https://inria.hal.science/hal-01414009> | V |
| Bordes, Karpman (Eurocrypt 2021) | The matrix model for `F2` and for SNI. NI and SNI gadgets to the order 11. Less randomness for 8 shares: 17 % for the SNI multiplication, 19 % for the refresh. <https://eprint.iacr.org/2019/1165> | A |
| Cassiers, Standaert (IEEE TIFS 2020, PINI) | The PINI1 multiplication uses `t (t + 1) / 2` random bits. <https://eprint.iacr.org/2018/438> | A |
| Cassiers, Standaert (TCHES 2019, issue 2) | A list of costs. SNI (ISW): `t (t + 1) / 2`. NI (Belaïd et al.): `⌊t^2 / 4⌋ + t`. PINI1: `t (t + 1) / 2`. PINI2: approximately `t^2 / 4 + 2 t + 1`. PINI2 is better for `t ≥ 9`. <https://tches.iacr.org/index.php/TCHES/article/view/7389> | V |
| Cassiers, Grégoire, Levi, Standaert (IEEE TC 2021, HPC) | HPC2 is a glitch-robust PINI AND gadget over `F2`. Its randomness is the same as that of DOM. <https://hal.science/hal-03133227> | V |
| Knichel, Moradi (CCS 2022, HPC3) | A glitch-robust PINI AND gadget with one clock cycle for each order. It uses two times the randomness. <https://eprint.iacr.org/2022/507> | A |
| Faust, Paglialonga, Schneider (Asiacrypt 2017) | Reuse of randomness between gadgets. <https://eprint.iacr.org/2017/869> | A |

### 1.4 Randomness of a full circuit

`s` is the size of the circuit.

| Paper | Random bits in total | Label |
| --- | --- | --- |
| Ishai, Sahai, Wagner (2003) | `O(t^2 s)` | A |
| Ishai et al. (ICALP 2013, robust generators) | `O(t^4)` up to logarithmic factors | A, <https://eprint.iacr.org/2013/671> |
| Coron, Greuet, Zeitoun (Eurocrypt 2020) | `O(t^2)` with some independent pseudo-random generators | A, <https://eprint.iacr.org/2019/1106> |
| Goyal, Ishai, Song (Eurocrypt 2022) | `O(t log(t s))` with the input encoder | A, <https://eprint.iacr.org/2022/250> |

Thus the lower bounds for one gadget do not add up over a circuit.

### 1.5 Bounds reported by the literature search

| Notion and field | Best known `R` | Best proved lower bound |
| --- | --- | --- |
| `d`-private, `F2`, compression model | `⌊d^2 / 4⌋ + d` explicit; `O(d log d)` without construction; `2, 4, 5` for `d = 2, 3, 4` | `d + 1` for `d ≥ 3`; `2` for `d = 2` |
| `d`-NI, large `F_q` | `d` (Algorithm 5) | `⌈d / 2⌉` with Condition 5.2 |
| `d`-NI, `F2` | `⌊d^2 / 4⌋ + d` | `⌈d / 2⌉` |
| `d`-SNI | ISW: `d (d + 1) / 2`; approximately `d^2 / 4 + O(d)` by tools to the order 11 | none found |
| `d`-PINI, `F2` | `t (t + 1) / 2` or approximately `t^2 / 4 + 2 t + 1` | none found |

The search found no new lower bound for a multiplication gadget from 2022 to 2026.
Sections 4 and 9 give separate project derivations for NI, SNI and PINI.

## 2. Randomness of a refresh gadget

### 2.1 Constructions

`n` is the number of shares. The order is `t = n - 1`.

| Gadget | Random elements | Security | Label |
| --- | --- | --- | --- |
| ISW refresh (full refresh) | `n (n - 1) / 2` | SNI | V |
| Simple additive refresh (`RefreshMasks`) | `n - 1` | Corrected: NI. For the XOR circuit at positive width and `n ≥ 3`, SNI fails at order `n - 1`. | S for the construction. D for the range, see below. |
| Parallel refresh of Barthe et al. 2017, `k` iterations | `k n` | One iteration is SNI for `n = 3, 4` and is not SNI for `n = 5`. | V |
| Barthe, Belaïd, Dupressoir, Fouque, Grégoire, Standaert, Strub (JCEN 2020) | `⌈t / 3⌉ (t + 1)` | `t`-SNI for each `t`, with a generic proof | V, <https://perso.uclouvain.be/fstandae/PUBLIS/210.pdf> |
| "RefreshZero" of the same paper | `2 (t + 1)` | `t`-SNI by a tool for small `t` | V |
| Battistello, Coron, Prouff, Zeitoun (CHES 2016) | `n (log2 n - 1 / 2)` for `n` a power of 2 | SNI | A, <https://eprint.iacr.org/2016/540> |
| Mathieu-Mahias (PhD thesis 2021) | Approximately one half of the row before, `O(n log n)` | SNI for each order, over each finite Abelian group | V, <https://theses.hal.science/tel-03537322> |
| Goudarzi, Prest, Rivain, Vergnaud (TCHES 2021, issue 3) | `(n log2 n) / 2` | Input-output separation (IOS), not SNI | V, <https://tches.iacr.org/index.php/TCHES/article/view/8987> |
| Cassiers et al., the repository `opt-refresh` | For `n = 2` to `16`: `1, 2, 4, 5, 7, 9, 11, 13, 15, 17, 20, 26, 28, 30, 32` | Glitch-robust SNI by the tool maskVerif. The gadgets were found by hand. | V, <https://github.com/cassiersg/opt-refresh> |
| Belaïd, Rivain, Rossi (Eurocrypt 2025) | Random updates of pairs | Not perfectly probing secure. Composable in the random probing model. | A, <https://eprint.iacr.org/2025/278> |

**Simple refresh (D).** In [Linear.lean](../../Masking/Gadgets/Linear.lean),
`refreshMasks_isNI` holds at every order. The private `refreshMasks_not_isSNI_two`
for `n ≥ 2` and positive width and the public `refreshMasks_three_not_isSNI` are
checked in Lean. For `n ≥ 3` the order `n - 1` conclusion follows by `IsSNI.mono`.
For two shares the stated order is one. A compiled guard in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean)
checks SNI there at width one. At width zero `refresh_zero_width` proves SNI for
three shares at order two.

**Three shares with two masks.** In the HPC construction compute `w = r₀ ⊕ r₁`
before combining it with `x₂`. Return `(x₀ ⊕ r₀, x₁ ⊕ r₁, x₂ ⊕ w)`.
The two masks are independent uniform bits. In [Refresh.lean](../../MaskingTest/Review/X2/Refresh.lean)
the build check for `twoMasks` is checked in Lean. Compiled guards for `orderTwo`
verify the Boolean instances of correctness, order-two SNI and uniform pairs.
The word argument is D on paper ([X2, §2](../reviews/X2.md)).

### 2.2 Lower bounds

The search found no published randomness lower bound for an SNI, NI or IOS refresh.

**Corrected:** For a pointwise correct `t`-SNI refresh on `n = t + 1` additive shares
over `F₂`, every projection onto `t` output positions is uniform at every fixed input.
Assume a uniform tape on a finite nonempty space. For `R` independent uniform bits
this requires `R ≥ t` (D).

Proof:

1. Let `c_1, …, c_{t+1}` be the output shares. Let `x` be the secret.
2. Apply SNI to a set of `t` output shares and no internal probe. The simulator gets no input share. Thus the joint distribution `D` of `(c_1, …, c_t)` does not depend on the input sharing.
3. The gadget is correct: `c_{t+1} = c_1 ⊕ … ⊕ c_t ⊕ x`.
4. Take an index `j ≤ t`. Replace `c_j` with `c_{t+1}` in the tuple. The new tuple is a set of `t` output shares also. Thus its distribution does not depend on `x`.
5. The map from the old tuple to the new tuple is a bijection for each `x`. A change of `x` by one bit is the same as a flip of the coordinate `j` of the old tuple. Thus `D` is invariant when the coordinate `j` flips.
6. This holds for each `j`. Thus `D` is uniform on `F2^t`.
7. The gadget has `2^R` random strings. Thus `2^t` divides `2^R`, and `R ≥ t`.

**Corrected:** For XOR words of width `k`, the sample count is divisible by
`(2^k)^t`. For `k ≥ 1` this gives at least `t` independent uniform random words.
At width zero the alphabet has one element and zero words suffice.
These results are D, checked in Lean by `refresh_uniform`, `tuple_dvd` and
`refresh_words` in [Uniform.lean](../../MaskingTest/Review/X2/Uniform.lean).
The count identities hold even for an empty tape space.

Over any finite abelian group, changing the secret translates one coordinate
in step 5. Invariance under all such translations gives uniformity. The total
determines the omitted share. Hence the full output is uniform on the fibre.
Counting independent uniform group elements gives the same lower bound for
a nontrivial group (D on paper).

The bound is tight for two and three Boolean shares. For four shares the bound
is three and the best construction found by the search uses four.

## 3. Lower bounds for shares, gates, and multiplications

Shares:

- **Corrected:** With an input, two reachable distinct secrets, nonempty randomness and every input share observable, `t`-probing security requires at least `t + 1` shares. Observing all shares determines their decode (D). The complete layout suffices for visibility. See `visible_shares` and the omitted-input example `missing_input` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean), both checked in Lean.
- Threshold implementations use no new randomness. A function of algebraic degree `d` needs at least `d + 1` shares at the first order. The usual higher-order threshold implementation uses `t d + 1` shares. (V in secondary sources: <https://eprint.iacr.org/2016/1061>.)
- With new randomness and a register stage, `d + 1` shares are sufficient at the order `d`. (V in a secondary source.)

Circuit size:

- Upper bounds: ISW gives `O(t^2)` for each gate. Goudarzi, Joux, Rivain (Asiacrypt 2018) and Goudarzi, Prest, Rivain, Vergnaud (2021) give `O(|C| n log n)` with a sharing that uses the fast Fourier transform. (V, <https://eprint.iacr.org/2017/929>.)
- `2 d + 1` bilinear multiplications are sufficient for `d`-SNI over a large field (Section 1.2). The paper gives no lower bound for this number.
- **The search found no lower bound for the size of a `t`-private circuit that is not trivial.**

Multiplicative complexity of the function without masking:

- Roy, Vivek (CHES 2013): lower bounds for the number of non-linear multiplications of an S-box. (A, <https://eprint.iacr.org/2013/345>.)
- Coron, Roy, Vivek (CHES 2014): `Ω(2^(n/2) / √n)` non-linear multiplications for an `n`-bit S-box in general. (A, <https://eprint.iacr.org/2014/890>.)
- Goudarzi, Rivain (CHES 2016): circuits with a low multiplicative complexity for bitslice masking. (A, <https://eprint.iacr.org/2016/557>.)

Impossibility results in near models:

- Ananth, Ishai, Sahai (Crypto 2018): for each gate basis there is a leakage probability `p < 1` such that leakage tolerance is not possible in general. This is the random probing model. (A, <https://eprint.iacr.org/2018/566>.)
- Moos, Moradi, Schneider, Standaert (TCHES 2019, issue 2): some hardware masking schemes have local flaws or composition flaws in the robust probing model. (V, <https://tches.iacr.org/index.php/TCHES/article/view/7392>.)

## 4. Results for the first order

**Is one random bit necessary for an AND gadget with 2 shares? The answer depends on the model.**

| Model | Answer | Source |
| --- | --- | --- |
| Correct two-share binary product with order-one NI | Corrected: `R ≥ 1` for arbitrary output functions. | D, checked in Lean by `multiplication_budget` at `d = 1` in [Multiplication.lean](../../MaskingTest/Review/X2/Multiplication.lean) |
| Homogeneous binary compression with order-one probing privacy | Corrected: `R ≥ 1`. The 2016 paper gives no statement at this order. | D, argument below |
| 1-probing security with uniform input sharings, each gate permitted | **No.** An AND gadget with 2 shares and no random bit exists. | The two items below |

- Biryukov, Dinu, Le Corre, Udovenko, "Optimal First-Order Boolean Masking for Embedded IoT Devices" (V, <https://orbilu.uni.lu/bitstream/10993/37740/1/Optimal_Masking.pdf>).
  - The paper does an exhaustive search over straight-line programs with AND, OR, XOR, and NOT. No intermediate value can be equal to a sensitive function.
  - The optimal masked AND is `z1 = (x1 ∧ y1) ⊕ (x1 ∨ ¬y2)`, `z2 = (x2 ∧ y1) ⊕ (x2 ∨ ¬y2)`. It uses no random bit and 7 basic operations.
  - The authors say that these expressions do not have the strong (composable) security proof.
- Shahmirzadi, Moradi (TCHES 2021, issue 1) (V, <https://tches.iacr.org/index.php/TCHES/article/view/8736>).
  - An AND gadget with 2 shares and no new mask. It is first-order secure with glitch-extended probes.

**Corrected:** At zero random bits, the observability premise of
`multiplication_budget` holds vacuously. The order-one NI bound therefore applies
without any compression hypothesis (D).

For probing privacy assume independent uniform two-share Boolean inputs and a
pointwise correct two-share AND output. At product zero the outputs agree.
At product one they are complements. Their individual laws must be independent
of the secrets, so both are fair. With zero fresh bits an XOR-only compression
of the elementary products is homogeneous bilinear. At secrets `(0,0)` the inputs
are `(u,u)` and `(v,v)`. A bilinear output vanishes when either bit is zero.
It can be true on at most one of four equally likely samples. This proves the
compression bound on paper. The [two final guards in Derivations.lean](../../MaskingTest/Review/X2/Derivations.lean#L64)
evaluate the two counting facts on `Bool × Bool`.

Other facts:

- A threshold implementation of AND with 3 shares needs no randomness. A uniform threshold implementation with 3 shares of a non-linear function with 2 inputs does not exist. (V in Shahmirzadi, Moradi.)
- Daemen (CHES 2017, "Changing of the Guards"): a uniform sharing of an S-box layer with no new randomness. (A)
- Gross, Stoffelen, De Meyer, Krenn, Mangard (2019): first-order masking of each circuit with 2 random bits in total. (A, <https://eprint.iacr.org/2018/1007>.)
- Feldtkeller et al. (TCHES 2022): reuse of randomness between SNI and PINI gadgets. The paper gives no closed formula for the optimum. (V, <https://eprint.iacr.org/2022/882>.)

A result from secure multi-party computation (a different model with `n ≥ 3` players):

- Kushilevitz, Ostrovsky, Prouff, Rosén, Thillard, Vergnaud (TCC 2019): no protocol computes AND privately with one random bit. 8 bits are sufficient. (V, <https://hal.science/hal-02395052>.)

## 5. Conversions between Boolean masking and arithmetic masking

**The search found no paper that proves a lower bound for the gates, the randomness, or the depth of a conversion.**
All results are constructions.

The search used these words together with "A2B", "B2A", "masked addition", "carry", and "algebraic degree": "lower bound", "impossibility", "optimal".
The search read the text or the abstract of: Coron, Tchulkine 2003; Vadnala, Großschädl 2013; Coron, Großschädl, Tibouchi, Vadnala 2015; Coron 2017; Coron, Gérard, Montoya, Zeitoun 2022; Bronchain, Cassiers 2022; Biryukov et al. 2017.

Known upper bounds:

| Direction | Result | Label |
| --- | --- | --- |
| Boolean to arithmetic, first order | Goubin 2001: a constant number of word operations for each `k`; one random word | V through later papers |
| Arithmetic to Boolean, first order | Goubin 2001, `5 k + 5` word operations for `k ≥ 1` | V through Coron, Tchulkine, <http://www.crypto-uni.lu/jscoron/publications/xoradd.pdf> |
| Arithmetic to Boolean and addition on Boolean shares, first order | `O(log k)` with a Kogge-Stone adder | A, <https://eprint.iacr.org/2014/891> |
| Higher order, two directions | `O(n^2 k)` (Coron, Großschädl, Vadnala 2014) | S |
| Higher-order Boolean to arithmetic | A cost that does not depend on `k`, `O(2^n)` (Coron 2017) | A, <https://eprint.iacr.org/2017/252> |

## 6. Arguments with the algebraic degree and with linear algebra

- **Degree bound.** A Boolean function of degree `d` needs at least `d - 1` AND gates over the basis (AND, XOR, 1). (V, Boyar and Peralta, Yale technical report 1260, 2003.)
- **Addition.**
  - The addition of an `n`-bit number and an `m`-bit number with a carry output has the multiplicative complexity `max(n, m)`. The upper bound is a chain of full adders. The lower bound is the degree of the top output bit. (V, Lemma 1 of the same report.)
  - Rosenbaum, ePrint 2026/3158: the exact multiplicative complexity of the addition of `k` words of `n` bits and a constant modulo `2^n`. For two words and the constant 0 it is `n - 1`. **The abstract says that the result for the addition is verified in Lean 4.** (A, <https://eprint.iacr.org/2026/3158>.)
- **Corrected:** Use bit gates in the common basis of binary AND, binary XOR, NOT and constants. Assume pointwise correctness for every share tuple and tape. The following general arguments are D on paper ([X2, §§4 and 5](../reviews/X2.md)).
  - **Degree.** Give each AND output its own variable. Each wire is affine in the original bits and these variables. Substitute the AND definitions in reverse gate order, reducing squares after each substitution. Each substitution raises the degree bound by at most one. Thus `c` ANDs give degree at most `c + 1`. For a general fan-in-two bit basis, each binary function is affine plus a possible product term, so the total gate count gives the same upper bound on degree minus one. AND depth `h` in the stated basis gives degree at most `2^h`.
  - **Top bit.** Pack both independently variable `k`-bit operands, with `k ≥ 1`. Over `F₂` the carry satisfies `C₀ = 0` and `C_(i+1) = x_i y_i + (x_i + y_i) C_i`. At `k ≥ 2` the term `x₀ y₀ ∏_{1 ≤ i ≤ k−2} x_i` occurs once in the top bit of the modular sum. Its degree is `k`. At width one the top bit is XOR. The corresponding borrow argument for Goubin's function is in note 02 §5.
  - **Boolean masking.** Require at least one input share per Boolean input. Put the input in one share and zero the remaining shares and the random tape. Decode each output by XOR. This preserves the function without adding ANDs or AND depth. The masked AND count is at least the multiplicative complexity in this basis.
  - **A2B.** Require at least two independently variable arithmetic input shares. Leave two words free and zero all other input words and the tape. XOR the output shares to obtain their sum modulo `2^k`. A2B and Boolean-masked addition each need at least `k - 1` AND gates and AND depth at least `⌈log₂ k⌉`.
  - **Boundary cases.** With zero Boolean shares the decoder reaches only false. A two-bit A2B with one arithmetic share can use direct wiring. For B2A, `(x ⊕ y, 0)` needs zero ANDs. Its arithmetic decoder may use ANDs. The costs of `noShares`, `oneShare` and `linearB2A` and the width-three degree witnesses for `topAdd` and `topPhi` are checked in Lean in [Arithmetic.lean](../../MaskingTest/Review/X2/Arithmetic.lean). The three correctness checks there are compiled guards.
- **Linear algebra as a tool.** The characterisations of Section 1 change a security statement into a statement about sums of probes. Bordes and Karpman give the condition for `F2` and an exhaustive checker.

## 7. Registers and latency

**The search found no paper with a proved lower bound for the registers, the memory, or the latency of a masked gadget.**
The literature gives constructions, trade-offs, and one open question.

- Moos et al. (TCHES 2019, issue 2): a multiplication with 2 clock cycles needs `(d + 1)^2 + (d + 1)` registers to be glitch-robust and composable. The paper leaves a solution with fewer registers, or a proof that none exists, as future work. (V)
- Gross, Iusupov, Bloem (TCHES 2018, issue 2): low latency without the compression of the shares. (A, <https://eprint.iacr.org/2017/1223>.)
- Sasdrich, Bilgin, Hutter, Marson (TCHES 2020, issue 2, LMDPL): first-order AES-128 in 10 clock cycles. (V abstract, <https://tches.iacr.org/index.php/TCHES/article/view/8553>.)
- The HPC paper: each glitch-robust SNI refresh can be changed to one clock cycle, at a cost of at most `d` registers. (V)
- Müller, Lammers, Moradi (TCHES 2024); Zhang, Nikova, Nikov (CCS 2024): designs with one clock cycle. (A, <https://eprint.iacr.org/2023/035>, <https://eprint.iacr.org/2024/891>.)

## 8. Open problems that the papers give

The items are in our words. Each item gives the location in the source.

1. Find an explicit construction for the upper bound `O(d log d)` over `F2`. — Belaïd et al. 2016, Section 4.4.4 of the thesis version. (V)
2. The gap for `d`-private compression over `F2`: the lower bound is `d + 1`, the explicit construction uses `⌊d^2 / 4⌋ + d`. (V)
3. A multiplication that is glitch-robust and composable with fewer registers or less randomness, or a proof that none exists. — Moos et al. 2019, Section 8.2.3. (V)
4. The optimal number of iterations of the parallel refresh. `⌈t / 3⌉` is proved. Fewer can be sufficient. — Barthe et al., JCEN 2020, end of Section 3. (V)
5. The smallest order at which the "RefreshZero" refresh needs a third encoding of zero. — the same paper, Section 4.2. (V)
6. Is one parallel refresh after the parallel multiplication always SNI? Barthe et al. 2017 gave this as a conjecture. It is false from the order 10 for a rotation by one. The case of a rotation by two is open. (V for the conjecture; V in slides for the rest)
7. The exact randomness of a private AND in the multi-party model: the lower bound is 2 and the upper bound is 8 (later 5). — Kushilevitz et al. 2019. (V)
8. Is the usual fast Fourier transform probing secure for some root `ω`? — Goudarzi et al. 2021, Section 5.3. (V)
9. No closed formula for the optimal quantity of reused randomness. — Feldtkeller et al. 2022. (V)

The small and concrete items are 4, 5, 6, and the small orders of 2 and 3.

## 9. Lower bounds and questions from the search

This list uses only the results of this search. The items with the label D are derivations of this project.

1. **Randomness of a multiplication in a general gate model.** The bound `d + 1` over `F2` holds for the compression model only. At `d = 1` it is false in a general gate model (Section 4). The search found no bound for `d ≥ 2` in a general gate model.
2. **Corrected:** At order one, homogeneous binary compression requires at least one fresh bit even for probing privacy with independent uniform inputs. NI requires at least one bit for any correct two-share binary product. See §4 for the argument, evaluations and `multiplication_budget` (D).
3. **The NI gap over a large field:** `⌈d / 2⌉ ≤ R ≤ d`. The smallest open case is `d = 2`: the lower bound is 1 and the construction uses 2.
4. **Corrected:** A pointwise correct `d`-SNI or `d`-PINI product on `d + 1` binary additive shares requires at least `d` independent uniform fresh bits. The two divisibility arguments are D, checked in Lean.
   - For SNI, fixing the second decoded operand to all ones makes every XOR total attainable. [Derivations.lean](../../MaskingTest/Review/X2/Derivations.lean) proves `sni_product_dvd` for bitwise AND, with divisor `(2^k)^d`. Use width one for bits.
   - For PINI, the output clause allows the requested input indices. A separate translation argument makes the last `d` outputs jointly uniform. [PiniProduct.lean](../../MaskingTest/Review/X2/PiniProduct.lean) proves `pini_product_uniform` and `pini_product_dvd` over a finite commutative ring. Use `F₂` for bits.
   - In either binary case `2^d` divides the number `2^R` of tapes, so `R ≥ d`. These arguments need no wires for the random coordinates.
5. **SNI refresh.** The search found no published lower bound. The bound `t` in §2.2 is tight for two and three Boolean shares. Whether three bits suffice for four shares remains open in the search.
6. **Corrected:** The search found no published conversion lower bound. The bit-level arguments in §6 and note 02 §5 give the following results and questions.
   - For positive width, at least `k - 1` AND gates for A2B with two independently variable arithmetic shares and for Boolean-masked addition with positive input share count (D).
   - does a first-order conversion from arithmetic masking to Boolean masking need a number of word operations that increases with `k`?
   - does a first-order conversion from Boolean masking to arithmetic masking need a random word?
7. **Corrected:** For positive Boolean input share counts and pointwise correctness, count AND gates in the same Boolean basis on both sides of the transfer (§6, D). One arbitrary nonlinear gate can cost several binary ANDs.
8. **Bilinear multiplications:** `2 d + 1` is the best known number for `d`-SNI. No lower bound.
9. **Registers and latency:** no formal bound.
10. The search of this project found no earlier machine-checked lower bound for masking. Sections 1.2, 2.2 and item 4 above identify the local kernel proofs.

Proofs in the literature that are the easiest to formalise, in the sequence of the effort:

1. Proposition 5.6 with Lemma 5.5 of the Crypto 2017 paper (approximately ten lines).
2. Theorem 4.4.3 with Lemma 4.4.1 and Lemma 4.4.2 of the Eurocrypt 2016 paper. It needs the characterisation theorem, which is longer.
3. The degree bound and Lemma 1 of Boyar and Peralta.
4. The share bound of threshold implementations.
