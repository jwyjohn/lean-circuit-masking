# Security notions for masked gadgets and their composition

Date of the search: 2026-12-27.

This note gives the definitions of the security notions, the relations between them, and the composition theorems, with their sources.
Its purpose is to make sure that the formal definitions of this framework agree with the literature.

## How to read this note

All definitions are in one common notation. They are in our words; they are not quotations.

| Label | Meaning |
| --- | --- |
| **V** | The text of the paper was read, or the text of a thesis or a book chapter of an author of the paper that contains it. |
| **R** | The item was read in a later paper that states the definition or the result again. |
| **S** | The item comes from a search result only. |
| **M** | The item comes from memory. It was not confirmed. |
| **D** | The item is a derivation of this project. “Checked in Lean” identifies kernel evidence. Compiled evaluations are labelled separately. |

Limits of the search:

- These hosts refused automated access: the IACR ePrint archive, the TCHES site, the ACM library, the Springer pages, and HAL.
- Thus these primary papers were **not read**: Ishai, Sahai, Wagner 2003; Barthe et al. (CCS 2016); Belaïd et al. (Eurocrypt 2016); Faust et al. (TCHES 2018); the HPC paper of Cassiers, Grégoire, Levi, Standaert; Belaïd, Goudarzi, Rivain (Asiacrypt 2018); Coron, Spignoli (Crypto 2021); Belaïd, Cassiers, Rivain, Taleb (Crypto 2023).
- The contents of the CCS 2016 paper were read as Chapter 4 of the PhD thesis of Belaïd. The numbers of its definitions below are the numbers of the **thesis**.

Main sources that were read:

- Belaïd, PhD thesis (2015): <https://www.cryptoexperts.com/sbelaid/thesis.pdf>
- Belaïd, the book chapter "Masking Security Proofs": <https://www.cryptoexperts.com/sbelaid/chapter_4_4.pdf>
- Belaïd, habilitation thesis (2026): <https://www.cryptoexperts.com/sbelaid/manuscrit_HDR.pdf>
- Rivain, habilitation thesis (2022): <https://matthieurivain.com/files/habilitation-thesis.pdf>
- Cassiers, Standaert (IEEE TIFS 2020), "CS20": <https://perso.uclouvain.be/fstandae/PUBLIS/237.pdf>
- Cassiers, Standaert (TCHES 2021, issue 2), "CS21": <https://d-nb.info/1228595976/34>
- Barthe et al. (JCEN 2020), "JCEN20": <https://perso.uclouvain.be/fstandae/PUBLIS/210.pdf>
- Goudarzi, Prest, Rivain, Vergnaud (TCHES 2021, issue 3), "the IOS paper": <https://pqshield.com/wp-content/uploads/2021/09/TCHES2021_3_21.pdf>
- Müller, Moradi (TCHES 2024, issue 4), "MM24": <https://d-nb.info/1343160030/34>
- Esgin et al., Plover (Eurocrypt 2024): <https://tprest.github.io/pdf/pub/plover.pdf>
- Kura, Takashima (2026): <https://arxiv.org/abs/2605.23316>

Common notation:

- A gadget `G` has `ℓ` input sharings `x_1 … x_ℓ` and `m` output sharings `y_1 … y_m`. Each sharing has `n` shares over a finite field or a finite abelian group.
- For a set `P` of wires, `G_P(x)` is the joint distribution of the wires in `P` for the fixed tuple `x` of input shares.
- For index sets `I = (I_1, …, I_ℓ)`, `x|_I` is the restriction of `x` to the shares in `I`.
- **Sim(P; I):** a randomized function `S` exists such that `S(x|_I)` has the distribution `G_P(x)` for each `x`.
- **Dep(P; I):** `G_P(x) = G_P(x')` for each `x`, `x'` with `x|_I = x'|_I`.

## 1. Definitions

### 1.1 `t`-probing security

- **Simulation form.** A simulator exists that gives the distribution of each set of at most `t` wires, for each secret input, without the secret. (V: Belaïd chapter, Definition 1.3; Rivain thesis, Definition 6; the IOS paper, Definition 2.)
- **Independence form.** For each set `P` of at most `t` probes, the joint distribution of the observations is independent of the secret, when the inputs have uniform sharings. (V: MM24, Definition 2; CS21, Definition 11.)
- **Conventions that change the meaning** (V): the input wires of a gadget are a part of its leakage. Many papers do not count the output wires of a gadget in its leakage, to prevent a double count in a composition.

### 1.2 Simulatability

- **`(S, Ω)`-SIM and `(S, Ω)`-NI.** For input positions `S` and observations `Ω`: `G` is `(S, Ω)`-SIM if a simulator computes the observations from the inputs at the positions `S`. `G` is `(S, Ω)`-NI if two inputs that agree on `S` give the same distribution of the observations. (V: Belaïd thesis, Definition 11.)
- **The function SIS.** `SIS_G(P, O)` is the least tuple of input index sets sufficient to simulate `P` and `O` (R, IronMask, Definition 1, citing Belaïd et al. 2016, full version, Lemma 7.5).
- **Corrected:** On the full product, the pointwise intersection of two sufficient families is sufficient. Finitely many input positions guarantee a unique least family (D, checked in Lean by `intersection` and `least_support` in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean)). Section 6 gives the domain conditions.
- The IronMask characterisation (R). Let `(I_1, …, I_ℓ) = SIS(P, O)`, `t1 = |P|`, `t2 = |O|`:

| Notion | Condition |
| --- | --- |
| `t`-NI | `card(I_i) ≤ t` |
| `t`-TNI | `card(I_i) ≤ t1 + t2` |
| `t`-SNI | `card(I_i) ≤ t1` |
| `(t, f)`-NI | `card(I_i) ≤ f(t1, t2)` |
| `t`-PINI | `card((I_1 ∪ … ∪ I_ℓ) \ O) ≤ t1` |

### 1.3 `t`-NI and `t`-TNI

- **`t`-NI:** each set of at most `t` observations is simulatable from at most `t` shares of each input. (V: Belaïd thesis, Definition 12.)
- **`t`-TNI (tight NI):** each set `Ω` of at most `t` observations is simulatable from at most `|Ω|` shares of each input. (V: Belaïd thesis, Definition 13.)
- **NI and TNI.** The search attributes the equivalence to Belaïd et al. (Eurocrypt 2016), full version, Proposition 7.4 (S). JCEN20 reports the result (V).
- Many later papers define "`t`-NI" directly in the tight form. (V: CS20, Definition 3; Bettale, Coron, Zeitoun 2018, Definition 1.)
- **Corrected:** Loose NI and tight NI are equivalent for finitely many input sharings on the full product when every input share is observable and `t < nI`, where `nI` is the input share count. Tight NI implies loose NI by the probe budget. The reverse implication is checked in Lean by `tight_of_loose` in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean) (D).
- **Boundary cases (D).** For three Boolean shares at order two, a sole parity observation of positions 0 and 1 has least support `{0,1}` (compiled guard for `pair` in [Support.lean](../../MaskingTest/Review/X2/Support.lean)). The loose allowance is two and the tight allowance is one. With two shares and `t = 2`, the same distinction holds even with both inputs visible. With infinitely many input sharings, visible shares and `t < nI` alone do not suffice (`Support.infinite_rows`, checked in Lean in the same file).

### 1.4 `t`-SNI

- Each set of `t1` internal probes and `t2` output shares with `t1 + t2 ≤ t` is simulatable from at most `t1` shares of each input. (V: Belaïd thesis, Definition 16; CS20, Definition 4; Bettale, Coron, Zeitoun 2018, Definition 2.)

### 1.5 `(t, f)`-NI

- `G` is `(t, f)`-NI if each set of `t1` internal probes and `t2` output probes with `t1 + t2 ≤ t` is simulatable from at most `f(t1, t2)` shares of each input. (V: JCEN20, Definition 1.)
- `t`-NI is the function `f(t1, t2) = t1 + t2`. `t`-SNI is the function `f(t1, t2) = t1`. (V: JCEN20, Remarks 1 and 2.)

### 1.6 Affine-NI

- An *affine gadget* is a product of slice functions. The slice `i` reads only the share `i` of each input, and its leakage is local to the slice. (V: Belaïd thesis, Definition 14.)
- Affine-NI is the older form of PINI. Each affine gadget is affine-NI. (V: Belaïd thesis, Definition 15 and Theorem 7.)

### 1.7 `t`-PINI

- `G` has `d` shares. `P` is a set of `t1` internal probes. `A` is a set of `t2` share indices. `G` is `t`-PINI if, for each `P` and `A` with `t1 + t2 ≤ t`, a set `B` of at most `t1` share indices exists such that `P` and the output shares with an index in `A` are simulatable from the input shares with an index in `A ∪ B`. (V: CS20, Definition 5.)
- With the same share count `d` on all inputs and outputs, `(d - 1)`-PINI implies `t`-PINI for every natural order `t` (R, CS21, footnote 4). For a finite output family this is checked in Lean by `all_orders` in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean) (D).

### 1.8 MIMO-SNI

- For `t1` internal probes and at most `t2` shares of each output, with `t1 + t2 ≤ t`: the observations are simulatable from at most `t1` input shares **in total**, not for each input. (V: CS20, Definition 6.)

### 1.9 O-PINI

- As PINI, but the simulator must also give **all output shares with an index in `B`**. (V: CS21, Definition 20.)
- CS21 also defines glitch-robust, transition-robust, and iterated transition-robust simulatability (Definitions 16 to 18).

### 1.10 Free-SNI

- Coron, Spignoli (Crypto 2021): for `t1` internal probes, a set `I` of at most `t1` indices exists such that the probes and the output shares in `I` are simulatable from the input shares in `I`, and the other output shares are uniform and independent, given the probes and those output shares. (S; the exact words were not confirmed.)
- It is not a pure simulation definition. (S)

### 1.11 Uniformity and IOS

- A *uniform refresh gadget* gives a uniform sharing of the same secret for each input sharing. (V: the IOS paper, Definition 4.)
- **`t`-IOS (input-output separation):** the gadget is uniform, and for each admissible pair of an input sharing and an output sharing, each set `W` of at most `t` wires is simulatable from at most `|W|` input shares and at most `|W|` output shares. (V: the IOS paper, Definition 5.)

### 1.12 Public outputs and inputs without sharing

- **`d`-NIo:** a gadget with public outputs. Each set of at most `d` intermediate variables is simulatable from the public outputs and at most `d` shares of each input. (V: Barthe et al., Eurocrypt 2018, Definitions 6 and 7.)
- **`t`-SNIu:** `t`-SNI with inputs that have no sharing. (V: Plover, Definition 8.)
- **`t`-NIU:** (R: Kura, Takashima 2026, Definition III.4, which gives it to the Raccoon paper.)

### 1.13 "Strong PINI"

- The search found no published definition. The tool maskVerif has a command `check_spini`. Its meaning was not confirmed.
- Two formalizations use the name "StrongPINI" for their own notions (see the note on formal verification).

### 1.14 Probe propagation

- CS20, Section II-C: the "propagated probes" are the input shares that the simulator of a gadget needs. A composition proof moves the probes backward through the circuit graph. (V)

### 1.15 Region probing

- A partition of the circuit into regions exists. Each set of probes with at most a fraction `r` of the wires of each region is simulatable. (V: the IOS paper, Definition 3; Rivain thesis, Definition 7.)

### 1.16 Random probing notions

The literature items are V, from the theses of Rivain and Belaïd.

- **`(p, ε)`-random probing security:** each wire leaks independently with the probability `p`. A simulator gives the leakage, except with the probability `ε`.
- **Failure function:** `f(p) = Σ_i c_i p^i (1 - p)^(s - i)`, where `c_i` is the number of wire sets of size `i` for which the simulation fails. `t`-probing security gives `c_1 = … = c_t = 0`.
- **`(t, p, ε)`-RPC (random probing composability):** for each set of at most `t` shares of each output, the leaking wires and those output shares are simulatable from at most `t` shares of each input, except with the probability `ε`.
- **`(t, f)`-RPE (random probing expandability):** a stronger form with independent failure events for the two inputs, and with a second case for the output set.
- **Amplification order `d`:** `f(p) = c_d p^d + …`. The bound is `d ≤ min(t + 1, (3 - ℓ)(n - t))`.
- **General RPC (probe distribution tables)** and **cardinal RPC** (Belaïd, Rivain, Rossi, Eurocrypt 2025): forms with envelopes that are indexed by output sets or by output cardinalities.

**Corrected:** In the library a failure compares the same wire set at two secret vectors
using the input law of `IsProbingSecure`. A superset preserves the same witness.
Security at order `t` excludes every failure set of size at most `t` (D, checked in Lean
by `Failure`, `failure_mono` and `no_small_failure` in [Observations.lean](../../MaskingTest/Review/X2/Observations.lean)).
The polynomial above additionally assumes a finite wire set and independent selection
of each wire with the same probability `p`. Its counting argument is D on paper.

### 1.17 Other notions from 2022 to 2026

- The "robust but relaxed" probing model and RR-PINI. (V: MM24, Definitions 6 and 7.)
- Notions for combined faults and probes (CINI). (S)
- "PF-PINI" (Iskander, Kirah 2026): a bound on preimage counts at the first order. **It is not the standard PINI.** (V)

## 2. Implications and separations

### 2.1 Implications

| # | Statement | Source |
| --- | --- | --- |
| 1 | `t`-SNI gives `t`-NI. | V: Belaïd chapter; Plover |
| 2 | Corrected: Loose NI and tight NI agree for finitely many input sharings, full product, visible shares and `t < nI`. | S and V. D, checked in Lean by [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean), `tight_of_loose` |
| 3 | Tight NI and a private input encoding at order `t` give probing security at that order under independent uniform sharing. | V, Belaïd chapter and CS20. D, checked in Lean by `IsNI.isProbingSecure` |
| 4 | The same implication applies to PINI. Additive sharing in a finite abelian group is private when `t < n`. | V, CS20, Proposition 2. D, checked in Lean by `IsPINI.isNI` and `addEncoding_isPrivate` |
| 5 | `t`-PINI gives tight `t`-NI by taking the requested output index set empty. | D, checked in Lean by `IsPINI.isNI` |
| 6 | `t`-MIMO-SNI gives `t`-PINI, and not the converse. | V: CS20, Proposition 6 |
| 7 | For gadgets with one input and one output: SNI gives PINI. | V: the IOS paper, Section 3.3 |
| 8 | O-PINI gives PINI. | V: CS21 |
| 9 | `(d - 1)`-PINI with `d` shares on every input and output gives PINI at every natural order. | R, CS21. D, checked in Lean by [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean), `all_orders` |
| 10 | Uniform and SNI gives IOS. Uniform and PINI gives IOS. (Refresh gadgets.) | V: the IOS paper |
| 11 | `d`-NI gives `d`-NIo for each set of public outputs. | V: Barthe et al. 2018, Lemma 1 |
| 12 | A `t`-SNI gadget with one output is `(t / 2, p, ε)`-RPC for an explicit `ε`. | V: Belaïd et al. 2020, Proposition 1 |
| 13 | `(t, f)`-RPE gives `(t, 2 f)`-RPC. | V: Belaïd et al. 2020 |
| 14 | Robust `d`-probing gives RR `d`-probing, which gives `d`-probing. The two are strict. | V: MM24 |

### 2.2 Separations

| Statement | Witness | Source |
| --- | --- | --- |
| NI does not give SNI. | Corrected: Three-share `RefreshMasks` at positive width and order two. | V, Belaïd thesis, Section 4.3.1. D, checked in Lean by `refreshMasks_isNI` and `refreshMasks_three_not_isSNI` |
| PINI does not give SNI, also for one input and one output. | Identity wiring on two Boolean shares at order one. | V, CS20. Compiled guards for `Gadget.wiring` in [Decisions.lean](../../MaskingTest/Review/X1/Decisions.lean) |
| SNI does not give PINI for two inputs. | ISW at `n ≥ 2`, `k ≥ 1`, order one. | D, checked in Lean by `iswMul_isSNI`, `IsSNI.mono` and `iswMul_not_isPINI`. See CS20, Proposition 5 |
| **PINI and SNI are not comparable in general.** | The preceding two examples. | |
| NI does not give PINI. | Corrected: Exchange two positions over at least two distinct values, with singleton randomness and positive order. | D, see the `reindex` examples below |
| Probing security does not give NI. | Corrected: The one-wire parity `a_0 ⊕ b_0 ⊕ b_1` at order one uses independent uniform Boolean sharings. Goubin B2A gives a circuit example for `k ≥ 2`. | D, see `parity` below. CS20 reports the separation (V) |
| PINI does not give O-PINI. | HPC2. | V: CS21 |
| IOS does not give SNI or PINI. | The refresh of the IOS paper with `O(n log n)` randomness. | V |
| A uniform gadget is not always SNI. | `RefreshMasks` at three shares, positive width and order two. The uniformity statement is attributed to Bettale, Coron, Zeitoun 2018, Lemma 1. | V |
| PINI does not extend to region probing. | `N` share-wise gadgets with `t` probes each, for `N > n / t`. | V: the IOS paper |

In [Components.lean](../../MaskingTest/Review/X2/Components.lean), NI of `reindex` and
XOR preservation for permutations of two positions are checked in Lean (D).
The positive-order PINI separation uses the output-index clause on paper.
The compiled guard for `parity` checks probing security. Its least support on the
full product uses one coordinate of the first input and two of the second (D on paper).
This specification includes only one observable wire.

## 3. Composition theorems

### 3.1 NI and SNI

- **Lemma.** If a gadget `G` with two inputs and a refresh `R` are `t`-SNI, the circuit `G(x, R(x))` is `t`-SNI. (V: Belaïd thesis, Lemma 4.)
- **General statement as it is used today.** A composite gadget is `t`-NI if all its gadgets are `t`-NI, and each output sharing of a gadget (and each input of the circuit) goes to at most one position that is not the input of an SNI refresh. (V: CS20, Proposition 1.)
- **Corrected:** Use the same order, one intermediate sharing (`Unique κ`) and independent randomness. The end interfaces can have several sharings (D, checked in Lean).
  - In [Composition.lean](../../Masking/Security/Composition.lean), NI after NI gives NI (`IsNI.comp`). SNI after NI gives SNI (`IsSNI.comp_isNI`).
  - For NI after SNI, `IsNI.comp_isSNI_tight` in the same file covers both stages. Only first-stage probes count towards the input allowance. The theorem `ni_after_sni` in [Derivations.lean](../../MaskingTest/Review/X2/Derivations.lean) derives SNI.
- **Library reuse rule (D, checked in Lean).** `IsNI.comp_refresh` gives NI for a two-input NI gadget on `x` and an SNI transform of `x`. An actual refresh also needs secret preservation. The SNI reuse lemma cited above has its own hypotheses and conclusion.
- **A formula for `(t, f)`-NI.** The sequence of `F1` and `F2` is `(t, f)`-NI with `f(t1, t2) = max { f1(u1, f2(u2, t2)) | u1 + u2 = t1 }`. (V: JCEN20, Proposition 1.)
- The result of the CCS 2016 paper is the soundness of a type system that adds SNI refresh gadgets. (V)

### 3.2 PINI

- **CS20, Proposition 3:** each composite gadget of `t`-PINI gadgets is `t`-PINI. The proof goes through the gadgets in the reverse topological sequence. (V)
- [Composition.lean](../../Masking/Security/Composition.lean) gives local rules at a common order and share count with finite output families (D, checked in Lean). `IsPINI.comp` allows any finite number of intermediate sharings. `IsPINI.par` uses disjoint input families. `IsPINI.mapInputs` and `IsPINI.comapOutputs` act on whole sharings. The library has no single theorem over arbitrary circuit graphs.
- CS20, Proposition 4: the trivial implementation of a linear function is `t`-PINI for each `t`. Proposition 5: an SNI refresh on one input and then an SNI multiplication is `t`-PINI. (V)

### 3.3 Tight private circuits

- Belaïd, Goudarzi, Rivain (Asiacrypt 2018): for circuits of ISW multiplications, share-wise additions, and ISW refresh gadgets with `n = t + 1`, a linear-algebra condition on the operands of the multiplications decides `t`-probing security. (S; the exact theorem was not confirmed.)
- **The first composition proof has an error.** Belaïd, Cassiers, Rivain, Taleb (Crypto 2023) correct it with free-SNI. (S)

### 3.4 IOS

- The IOS paper, Theorem 1: a compiler that puts an IOS refresh after each gate gives region probing security, with an explicit rate. (V)

### 3.5 Random probing

- **RPC composition:** a compiler with `(t, p, ε)`-RPC gadgets gives a circuit that is `(p, |C| ε)`-random probing secure. (V: Belaïd et al. 2020, Theorem 1.)
- **RPE expansion:** `k` levels of expansion give the failure function `f` applied `k` times. (V: Belaïd et al. 2020, Theorem 2.)

### 3.6 Which composition theorem has a machine-checked proof

- EasyCrypt: the SNI proofs of the refresh and of the multiplication are machine-checked for each order (V: Belaïd thesis, Sections 4.1 and 4.3). The composition result is the soundness of a type system. The search found **no statement** that this composition theorem is machine-checked.
- maskVerif, IronMask, fullVerif, and the other tools examine a fixed order. They are not proofs in a proof assistant.
- Lean 4 and Rocq: composition for fixed wiring patterns, and for GF(2) circuits with one gadget set. See the note on formal verification.
- **The search found no proof-assistant proof of:** the general NI and SNI composition statement (CS20, Proposition 1), the PINI composition for an arbitrary graph (CS20, Proposition 3), the result for tight private circuits, or the RPC and RPE composition.

## 4. Robust probing model

The primary paper (Faust, Grosso, Merino Del Pozo, Paglialonga, Standaert, TCHES 2018) was not read. The literature items are R unless labelled otherwise.

- **Glitch-extended probe:** a probe on a wire gives all register outputs and primary inputs that go to the wire through combinational logic.
- **Transition-extended probe:** a probe gives the values of the wire in two adjacent clock cycles.
- **Coupling:** a probe also gives some adjacent wires.
- **Robust `d`-probing security:** each set of at most `d` extended probes is independent of the secret.
- **Robust NI, SNI, PINI:** the same definitions with extended probes. For a glitch-robust SNI gadget, the output probes must be on registers.
- **Composition with glitches.** If the inputs of each gadget have no glitches, a composition strategy that uses simulatability also holds in the glitch-robust model. Thus a composition of glitch-robust PINI gadgets is probing secure with glitches. (R: CS21, Lemma 1.)
- **Transitions.** CS21, Theorems 1 and 2: compositions of O-PINI gadgets that are robust for transitions. (V)
- **Gadgets** (V: Knichel, Moradi 2022; CS21):
  - HPC1: a DOM AND with a refresh of one input; latency 2.
  - HPC2: randomness `d (d + 1) / 2`; latency 2; glitch-robust PINI; not O-PINI; GF(2) only.
  - HPC3: latency 1; randomness `d (d + 1)`; PINI with glitches.
  - Share-wise linear gadgets with `d + 1` shares stay `d`-PINI with glitches.

**Corrected:** To infer the ordinary notion, every original test must be admissible
and recoverable from its extended observation with the same input allowance.
For finite extensions containing each original wire, restriction suffices.
The budgets count the original probes and output requests. A register restriction
requires coverage of every required output test.
The containment case is D, checked in Lean by `standard_ni`, `standard_sni` and
`standard_pini` in [Observations.lean](../../MaskingTest/Review/X2/Observations.lean).

## 5. Random probing and noisy leakage

- **Noisy function** (Prouff, Rivain, Eurocrypt 2013): a leakage function `f` is `δ`-noisy if the distance between the distribution of `X` and the distribution of `X` given `f(X)` is at most `δ` on average. (V: Rivain thesis, Definition 12.)
- **Reduction** (Duc, Dziembowski, Faust, Eurocrypt 2014): a `δ`-noisy function is a function of a random probing function with `p ≤ δ |X|`. Thus random probing security gives noisy leakage security. (V: Rivain thesis, Lemma 1.)
- **Probing gives random probing** by a Chernoff bound: `t`-probing security gives `(p, ε)`-random probing security with `p` of the order `t / |C|`. The constants are different in different texts. Derive them again; do not cite them. (V)
- **Leakage rates that are tolerated** (V unless the item has a different label):
  - ISW with the reduction: `p = O(1 / n)`.
  - Constant rates: approximately `2^-26` for the older constructions; approximately `2^-8` for Belaïd et al. 2020; `2^-7.5` for the RPE gadgets with 3 shares of Belaïd, Rivain, Taleb 2021.

## 6. Simulation and "depends only on the shares in `S`"

- **Lemma (simulation is equivalent to non-interference).** For each gadget `G`, each `S`, and each `Ω`: `G` is `(S, Ω)`-SIM if and only if `G` is `(S, Ω)`-NI. Proof of the difficult direction: the simulator puts 0 in the input shares that it does not have, and then it runs `G`. (V: Belaïd thesis, Lemma 2, with a proof. This is the published proof of the equivalence.)
- **Corrected:** On the full product with `Inhabited V`, filling omitted coordinates with `default` gives a total simulator. It uses fresh randomness of type `R` and reproduces the exact distribution with no cost bound (D, checked in Lean by [`simulatable_iff_exists_simulator`](../../Masking/Security/Simulatable.lean)). The example `empty_values` in [Semantics.lean](../../MaskingTest/Review/X1/Semantics.lean) shows the issue with empty values. On a nonempty restricted domain one can choose a valid completion for each attainable restriction and a fixed input for the other restrictions (D on paper).
- **Corrected:** On the full product, `Dep(P; S₁)` and `Dep(P; S₂)` give `Dep(P; S₁ ∩ S₂)`. Mix the coordinates of the two inputs using the first input on `S₁`. For finitely many input positions, intersecting all sufficient families gives the least support. On the diagonal of Boolean pairs with XOR zero, either coordinate determines the first one and the empty set does not. These results are D, checked in Lean by `intersection`, `least_support` and the `Diagonal` examples in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean).
- The predicate `eventuallyEqual` in [Support.lean](../../MaskingTest/Review/X2/Support.lean) illustrates the infinite case. Any one row can be omitted, yet the predicate varies. Hence no least support exists for that predicate (D on paper). The related loose NI example is checked in Lean by `Support.infinite_rows`.
- **A form with conditional independence.** Kura, Takashima 2026, Theorem V.1. (V)

## 7. Arithmetic masking

- **The definitions do not depend on the structure.** CS20 works over a finite field. The IOS paper works over each field with linear sharings. Plover works over each finite commutative ring. NI, SNI, and PINI use only sets of share indices. (V)
- **Corrected:** Uniform sampling on a finite nonempty decoder fibre requires no group operation. Uniformity of each share is a separate property. A nonassociative decoder can give uniform marginals (D, checked in Lean by `uniform_table` in [Semantics.lean](../../MaskingTest/Review/X1/Semantics.lean)). [Encoding.lean](../../Masking/Security/Encoding.lean) defines `Encoding.Sharing` by the decoder alone. The sum decoder accepts an additive commutative monoid. The arithmetic privacy theorem `addEncoding_isPrivate` uses a finite additive commutative group.
- **Corrected:** Distributivity enters the decoded product identity in `ISW.xorSum_matrix`. Simulation itself is a condition on observation laws (D). See §4 for the separate hardware claims.
- **Mixed gadgets (conversions).** The definitions are the same, with input shares and output shares in different groups. Bettale, Coron, Zeitoun 2018, Theorem 2: the B2A conversion is SNI in the form "`t_c` probes and the output shares in `O` with `t_c + |O| < n` are simulatable from at most `t_c` input shares". (V)
- **Different numbers of shares.**
  - Bettale, Coron, Zeitoun 2018, **Lemma 7**: the gadget `C_n` has `n + 1` input shares and `n` output shares. For `t_c + |O| < n` the observations are simulatable from at most `t_c` input shares. For `t_c + |O| = n` there is a second case: the observations are simulatable from the XOR of all input shares. This second case is not a standard clause. (V)
  - **Corrected:** In the library at total `n`, `BCZ.Budget` permits up to `n` individual inputs or the XOR of all `n + 1` inputs. Below `n` it permits at most `t_c` individual inputs (D, checked in Lean by `BCZ.simulate` with the boundary example `boundary_request` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean)).
  - The gadgets "Double" (`m` to `2 m` shares) and "Half": the thesis of Belaïd says that the NI notions extend to gadgets with different numbers of shares. (V)
- **A gap.** The search found no definition of PINI for a gadget with different numbers of input shares and output shares, or with different groups.

## 8. Facts that are in common use

**(a) "A share-wise gadget is NI and PINI for each order."**
This is published with short proofs: Belaïd thesis, Theorem 7 (V); CS20, Proposition 4 (V).
For each wire, fix at most one position per input. If agreement there determines
the wire for every fixed tape, the gadget is NI. For PINI, assign each wire one
common index across the inputs. Output position `j` must have index `j` (D, checked
in Lean by `isNI_of_share_local` and `isPINI_of_index_local`).
An affine constant must be distributed so that its shares decode to that constant.

**(b) Uniformity of a refresh.** The search found no published proof of the following lemma.

- **Corrected:** Assume pointwise correctness, order `n - 1` SNI and a uniform tape on a finite nonempty space. For each fixed input, every choice of `n - 1` output positions is jointly uniform. For XOR shares this and the sample divisibility are D, checked in Lean by `refresh_uniform` and `tuple_dvd` in [Uniform.lean](../../MaskingTest/Review/X2/Uniform.lean). For independent uniform words of width `k ≥ 1`, `refresh_words` gives at least `n - 1` words. See note 04 §2.2 for the argument over a finite abelian group (D on paper).
- **Corrected:** At three shares and order one, `(0, r, x₁ − r + x₂ + x₃)` has a constant first output. With a nontrivial finite abelian group and uniform `r`, each running sum after subtracting `r` is uniform at fixed inputs. This gives order-one SNI while the first two outputs lack joint uniformity (D on paper). Compiled guards for `orderOne` in [Refresh.lean](../../MaskingTest/Review/X2/Refresh.lean) check correctness, SNI and nonuniformity for bits.

**(c) "NI is not closed under composition with fan-out."**
Sources for the pattern (V): Belaïd thesis, Section 4.2.3; CS20, Figure 3.
**Corrected:** The two examples concern components with different input domains (D).
The following component facts are checked in Lean in [Components.lean](../../MaskingTest/Review/X2/Components.lean).

1. `iswMul_isSNI 2 k` gives order-one SNI for the original gadget with two input sharings. Identifying its inputs with `Gadget.mapInputs` gives a gadget with one input sharing.
2. The `copies` example repeats one output sharing and preserves PINI. The `reindex` examples give NI and preservation of XOR under a permutation. `xorGadget_isNI` applies to two input sharings at every order.

The two claims about leakage after combining the components and the minimality of these examples are **not proved** in the review.

**(d) Other points that texts do not always write.**

- **Corrected:** Loose NI and tight NI agree under the finite, full-product, visible-input and `t < nI` hypotheses of §1.3 (D, checked in Lean by `tight_of_loose` in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean)).
- **Corrected:** Binary intersection holds on the full product. Finitely many input positions suffice for a least support (D, checked in Lean by `intersection` and `least_support` in the same file). Section 6 covers restricted and infinite domains.
- NI and privacy of the input encoding at the same order give probing security for independent uniform input sharings (V, CS20. D, checked in Lean by `IsNI.isProbingSecure`).
- Two composition proofs in this area had errors that later papers corrected: the proof for tight private circuits (S) and a proof for quasilinear masking (V). Thus a composition argument that looks simple can be incorrect.

## 9. Relation to this framework

How the definitions of the library agree with the literature:

| Library | Form | Source with the same form |
| --- | --- | --- |
| `Simulatable` | The form Dep, on the full product domain of share tuples | Belaïd thesis, Definition 11 |
| `simulatable_iff_exists_simulator` | Equivalence of Sim and Dep with inhabited share values | Belaïd thesis, Lemma 2 |
| `IsNI` | At most `P.card` shares of each input | CS20, Definition 3 |
| `IsSNI` | `P.card + O.card ≤ t`. Count output positions across all outputs. Allow `P.card` shares per input. | CS20, Definition 4 |
| `IsPINI` | `P.card + A.card ≤ t`. A common share count and one extra set `B` with `B.card ≤ P.card`. Each input supplies `A ∪ B`. | CS20, Definition 5 |
| `IsProbingSecure` | Independent uniform input sharings and independent gadget tape, for a surjective decoder and nonempty randomness | CS21, Definition 11 |

**Corrected:** A circuit probe selects a program input, a gate output or `none`,
which reads `default`. Every program input is observable. A complete layout has a
program input for every declared share and random value. Standard builds are complete.
`WellFormed` only requires each output to select a program wire. Sources can be
omitted or repeated in a general layout. These facts are D, checked in Lean by
`MaskedCircuit.complete_build`, `toGadget_wire_input_share`, `toGadget_wire_input_rand`
and `toGadget_wire_none` in [Masked.lean](../../Masking/Circuit/Masked.lean), and
`visible_shares` and `missing_input` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean).
The visibility hypotheses appear in [Simulation.lean](../../MaskingTest/Review/X2/Simulation.lean)
(`tight_of_loose`) and [Multiplication.lean](../../MaskingTest/Review/X2/Multiplication.lean)
(`multiplication_budget`).

**Counting and budgets (D).** A probe reads one whole value. `P` may contain outputs.
SNI and PINI charge each wire in `P` as internal. Their output requests count positions
and indices respectively, even when positions name the same wire. The image in
`outWires` or `outWiresAt` counts a repeated wire once (`duplicated_output` in
[Semantics.lean](../../MaskingTest/Review/X1/Semantics.lean), checked in Lean).

The convention that excludes output wires from the internal set gives the same
SNI and PINI conditions here (D on paper). Move each such wire in `P` to one
representative output position for SNI or its index for PINI. This costs at most
one output request per removed wire. Restrict the new view to the original wires.
For PINI add the moved indices to the extra input set `B`. The removed probes pay
for them. The reverse implication follows by restricting the allowed internal sets.

**Boundary cases (D).** With no wires there can be no output positions.
At order zero only empty requests occur. With no output positions SNI reduces to NI.
With no output labels, PINI still requires a common set of input indices.
For NI a set of at least `nI` probes can use all inputs. Smaller sets still have
their own bounds. For PINI at `P.card + A.card ≥ n`, the extra set can contain
every index outside `A`. See `ni_all_orders` and `pini_all_orders` in
[Semantics.lean](../../MaskingTest/Review/X1/Semantics.lean), checked in Lean.
With one share, NI and PINI hold at every order. SNI still constrains output-only
observations. Once the order reaches the output share count, SNI requires the
whole sharing of each output to have the same law at every fixed input.
With a nonempty tape space this precludes a nonconstant decoded output.

On an empty sample space all counts vanish. A cross-product comparison against
that space holds automatically. Zero random ports give one tape. An empty input family
or zero input shares give one input tuple. At zero shares only its decode is reachable.
With one possible value, including `BitVec 0`, every observation is constant.
For two distinct reachable secrets, full observation of an input distinguishes
their disjoint fibres. A complete layout permits this observation at order `nI`.
See `empty_middle`, `empty_coins`, `empty_simulation`, `missing_secret` and
`zero_shares` in [Semantics.lean](../../MaskingTest/Review/X1/Semantics.lean) and
`zero_width_sni` in [Circuits.lean](../../MaskingTest/Review/X1/Circuits.lean)
for cases checked in Lean.

The [library theorem tables](../../README.md#status) give the orders, widths and
share counts of the separations. The [review modules](../../MaskingTest/Review/X2/)
contain separate proofs of the conditional NI equivalence, support lemmas, PINI
order extension and XOR refresh uniformity described above.

Other items outside the base library include the following.

- MIMO-SNI, O-PINI, `(t, f)`-NI and IOS.
- The combined claims of §8(c).
- A PINI notion for different numbers of input shares and output shares.
- The second case of Lemma 7 of Bettale, Coron, Zeitoun 2018 as a general notion.

## 10. Items that the search could not confirm

- The definition numbers of the CCS 2016 paper (this note gives the thesis numbers).
- The exact statements of: Belaïd et al. 2016, Definition 7.3, Proposition 7.4, and Lemma 7.5; free-SNI; the theorem for tight private circuits; the theorems of the Crypto 2023 paper; the primary definitions of the robust probing model; the definitions of NIU in the Raccoon paper.
- "Strong PINI": no definition found.
