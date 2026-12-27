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
| **D** | The item is a derivation of this project. It is not from a source. Use it as a lemma to prove. |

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
- **The function SIS.** `SIS_G(P, O)` is the smallest tuple of input index sets from which the probes `P` and the output shares `O` are simulatable. It is unique because of an intersection lemma: an observation that is simulatable from two sets is simulatable from their intersection. (R: the IronMask paper, Definition 1; the lemma is given to Belaïd et al. 2016, full version, Lemma 7.5.)
- The IronMask characterisation (R). Let `(I_1, …, I_ℓ) = SIS(P, O)`, `t1 = |P|`, `t2 = |O|`:

| Notion | Condition |
| --- | --- |
| `t`-NI | `|I_i| ≤ t` |
| `t`-TNI | `|I_i| ≤ t1 + t2` |
| `t`-SNI | `|I_i| ≤ t1` |
| `(t, f)`-NI | `|I_i| ≤ f(t1, t2)` |
| `t`-PINI | `|(I_1 ∪ … ∪ I_ℓ) \ O| ≤ t1` |

### 1.3 `t`-NI and `t`-TNI

- **`t`-NI:** each set of at most `t` observations is simulatable from at most `t` shares of each input. (V: Belaïd thesis, Definition 12.)
- **`t`-TNI (tight NI):** each set `Ω` of at most `t` observations is simulatable from at most `|Ω|` shares of each input. (V: Belaïd thesis, Definition 13.)
- **NI is equivalent to TNI.** Belaïd et al. (Eurocrypt 2016), full version, Proposition 7.4 (S). JCEN20 confirms that the result is in that paper (V).
- Many later papers define "`t`-NI" directly in the tight form. (V: CS20, Definition 3; Bettale, Coron, Zeitoun 2018, Definition 1.)
- **Conditions for the equivalence (D).** The equivalence needs (a) `t < n`, and (b) input shares that are probe-able wires. A counterexample without (b): `n = 3`, `t = 2`, and a gadget whose only wire that is not an input is `w = x_1 + x_2`. The probe `w` alone needs 2 shares. With probes on inputs, the set `{w, x_3}` needs 3 shares, thus the gadget is not 2-NI, and the equivalence holds again.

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
- A gadget with `d` shares that is `(d - 1)`-PINI is `t`-PINI for each `t`. (R: CS21, footnote 4.)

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

All items are V, from the theses of Rivain and Belaïd.

- **`(p, ε)`-random probing security:** each wire leaks independently with the probability `p`. A simulator gives the leakage, except with the probability `ε`.
- **Failure function:** `f(p) = Σ_i c_i p^i (1 - p)^(s - i)`, where `c_i` is the number of wire sets of size `i` for which the simulation fails. `t`-probing security gives `c_1 = … = c_t = 0`.
- **`(t, p, ε)`-RPC (random probing composability):** for each set of at most `t` shares of each output, the leaking wires and those output shares are simulatable from at most `t` shares of each input, except with the probability `ε`.
- **`(t, f)`-RPE (random probing expandability):** a stronger form with independent failure events for the two inputs, and with a second case for the output set.
- **Amplification order `d`:** `f(p) = c_d p^d + …`. The bound is `d ≤ min(t + 1, (3 - ℓ)(n - t))`.
- **General RPC (probe distribution tables)** and **cardinal RPC** (Belaïd, Rivain, Rossi, Eurocrypt 2025): forms with envelopes that are indexed by output sets or by output cardinalities.

### 1.17 Other notions from 2022 to 2026

- The "robust but relaxed" probing model and RR-PINI. (V: MM24, Definitions 6 and 7.)
- Notions for combined faults and probes (CINI). (S)
- "PF-PINI" (Iskander, Kirah 2026): a bound on preimage counts at the first order. **It is not the standard PINI.** (V)

## 2. Implications and separations

### 2.1 Implications

| # | Statement | Source |
| --- | --- | --- |
| 1 | `t`-SNI gives `t`-NI. | V: Belaïd chapter; Plover |
| 2 | `t`-NI is equivalent to `t`-TNI (for `t < n`, with probe-able inputs). | S and V; conditions: D |
| 3 | `t`-NI with uniform input sharings (`t < n`) gives `t`-probing security. | V: Belaïd chapter; CS20 |
| 4 | `t`-PINI with more than `t` shares gives `t`-probing security. | V: CS20, Proposition 2 |
| 5 | `t`-PINI gives `t`-NI in the tight form. | D (direct) |
| 6 | `t`-MIMO-SNI gives `t`-PINI, and not the converse. | V: CS20, Proposition 6 |
| 7 | For gadgets with one input and one output: SNI gives PINI. | V: the IOS paper, Section 3.3 |
| 8 | O-PINI gives PINI. | V: CS21 |
| 9 | `(d - 1)`-PINI on `d` shares gives `t`-PINI for each `t`. | R: CS21 |
| 10 | Uniform and SNI gives IOS. Uniform and PINI gives IOS. (Refresh gadgets.) | V: the IOS paper |
| 11 | `d`-NI gives `d`-NIo for each set of public outputs. | V: Barthe et al. 2018, Lemma 1 |
| 12 | A `t`-SNI gadget with one output is `(t / 2, p, ε)`-RPC for an explicit `ε`. | V: Belaïd et al. 2020, Proposition 1 |
| 13 | `(t, f)`-RPE gives `(t, 2 f)`-RPC. | V: Belaïd et al. 2020 |
| 14 | Robust `d`-probing gives RR `d`-probing, which gives `d`-probing. The two are strict. | V: MM24 |

### 2.2 Separations

| Statement | Witness | Source |
| --- | --- | --- |
| NI does not give SNI. | `RefreshMasks` is `t`-NI and not `t`-SNI for `t ≥ 2`. | V: Belaïd thesis, Section 4.3.1 |
| PINI does not give SNI, also for one input and one output. | The share-wise linear gadget is PINI for each `t` and not SNI. | V: CS20 |
| SNI does not give PINI for two inputs. | The ISW multiplication: a probe on `a_i * b_j` with `i ≠ j` needs two share indices from one internal probe. | D; in agreement with CS20, Proposition 5 |
| **PINI and SNI are not comparable in general.** | The two rows before. | |
| NI does not give PINI. | The gadget that exchanges two shares: `y_0 = x_1`, `y_1 = x_0`. | D |
| Probing security does not give NI. | A wire `w = a_0 ⊕ b_0 ⊕ b_1` is independent of the secrets for uniform sharings, but it needs the two shares of `b`. Also: the first-order B2A of Goubin (see Section 9). | D; CS20 says that NI is not necessary (V) |
| PINI does not give O-PINI. | HPC2. | V: CS21 |
| IOS does not give SNI or PINI. | The refresh of the IOS paper with `O(n log n)` randomness. | V |
| A uniform gadget is not always SNI. | `RefreshMasks`: each `n - 1` outputs are uniform (Bettale, Coron, Zeitoun 2018, Lemma 1), but the gadget is not SNI. | V |
| PINI does not extend to region probing. | `N` share-wise gadgets with `t` probes each, for `N > n / t`. | V: the IOS paper |

## 3. Composition theorems

### 3.1 NI and SNI

- **Lemma.** If a gadget `G` with two inputs and a refresh `R` are `t`-SNI, the circuit `G(x, R(x))` is `t`-SNI. (V: Belaïd thesis, Lemma 4.)
- **General statement as it is used today.** A composite gadget is `t`-NI if all its gadgets are `t`-NI, and each output sharing of a gadget (and each input of the circuit) goes to at most one position that is not the input of an SNI refresh. (V: CS20, Proposition 1.)
- **Chains (D, in agreement with S).** For gadgets with one input and one output: NI after NI is NI. SNI after NI is SNI. NI after SNI is SNI.
- **A formula for `(t, f)`-NI.** The sequence of `F1` and `F2` is `(t, f)`-NI with `f(t1, t2) = max { f1(u1, f2(u2, t2)) | u1 + u2 = t1 }`. (V: JCEN20, Proposition 1.)
- The result of the CCS 2016 paper is the soundness of a type system that adds SNI refresh gadgets. (V)

### 3.2 PINI

- **CS20, Proposition 3:** each composite gadget of `t`-PINI gadgets is `t`-PINI. The proof goes through the gadgets in the reverse topological sequence. (V)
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

The primary paper (Faust, Grosso, Merino Del Pozo, Paglialonga, Standaert, TCHES 2018) was not read. All items are R.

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

## 5. Random probing and noisy leakage

- **Noisy function** (Prouff, Rivain, Eurocrypt 2013): a leakage function `f` is `δ`-noisy if the distance between the distribution of `X` and the distribution of `X` given `f(X)` is at most `δ` on average. (V: Rivain thesis, Definition 12.)
- **Reduction** (Duc, Dziembowski, Faust, Eurocrypt 2014): a `δ`-noisy function is a function of a random probing function with `p ≤ δ |X|`. Thus random probing security gives noisy leakage security. (V: Rivain thesis, Lemma 1.)
- **Probing gives random probing** by a Chernoff bound: `t`-probing security gives `(p, ε)`-random probing security with `p` of the order `t / |C|`. The constants are different in different texts. Derive them again; do not cite them. (V)
- **Leakage rates that are tolerated** (V unless the item has a different label):
  - ISW with the reduction: `p = O(1 / n)`.
  - Constant rates: approximately `2^-26` for the older constructions; approximately `2^-8` for Belaïd et al. 2020; `2^-7.5` for the RPE gadgets with 3 shares of Belaïd, Rivain, Taleb 2021.

## 6. Simulation and "depends only on the shares in `S`"

- **Lemma (simulation is equivalent to non-interference).** For each gadget `G`, each `S`, and each `Ω`: `G` is `(S, Ω)`-SIM if and only if `G` is `(S, Ω)`-NI. Proof of the difficult direction: the simulator puts 0 in the input shares that it does not have, and then it runs `G`. (V: Belaïd thesis, Lemma 2, with a proof. This is the published proof of the equivalence.)
- **Conditions that the proof uses** (V and D):
  1. The simulation is perfect: the distributions are equal.
  2. The simulator is an arbitrary probabilistic function. There is no bound on its cost.
  3. The quantification is over **all tuples of shares** (the full product domain). It is not over the sharings of one secret, and not over a distribution. The proof needs this.
  4. The simulator can use its own randomness.
- **The intersection lemma (D).** `Dep(P; S1)` and `Dep(P; S2)` give `Dep(P; S1 ∩ S2)` on a product domain. It is false if the inputs are only the sharings of one secret.
- **A form with conditional independence.** Kura, Takashima 2026, Theorem V.1. (V)

## 7. Arithmetic masking

- **The definitions do not depend on the structure.** CS20 works over a finite field. The IOS paper works over each field with linear sharings. Plover works over each finite commutative ring. NI, SNI, and PINI use only sets of share indices. (V)
- **What depends on the structure** (V and D): a uniform sharing needs a group. A share-wise gadget must be local to a slice. The SNI proof of the ISW multiplication needs a product that distributes over the addition. Some hardware gadgets are glitch-robust over GF(2) only.
- **Mixed gadgets (conversions).** The definitions are the same, with input shares and output shares in different groups. Bettale, Coron, Zeitoun 2018, Theorem 2: the B2A conversion is SNI in the form "`t_c` probes and the output shares in `O` with `t_c + |O| < n` are simulatable from at most `t_c` input shares". (V)
- **Different numbers of shares.**
  - Bettale, Coron, Zeitoun 2018, **Lemma 7**: the gadget `C_n` has `n + 1` input shares and `n` output shares. For `t_c + |O| < n` the observations are simulatable from at most `t_c` input shares. For `t_c + |O| = n` there is a second case: the observations are simulatable from the XOR of all input shares. This second case is not a standard clause. (V)
  - The gadgets "Double" (`m` to `2 m` shares) and "Half": the thesis of Belaïd says that the NI notions extend to gadgets with different numbers of shares. (V)
- **A gap.** The search found no definition of PINI for a gadget with different numbers of input shares and output shares, or with different groups.

## 8. Facts that are in common use

**(a) "A share-wise gadget is NI and PINI for each order."**
This is published with short proofs: Belaïd thesis, Theorem 7 (V); CS20, Proposition 4 (V).
Conditions that are not always written: each internal wire of the slice `i` depends only on the shares `i`; the output share `i` is at the index `i`.

**(b) "A `t`-SNI refresh makes `n - 1` output shares uniform."**
The search did not find this as a lemma with a proof.

- **Lemma (D), for `n = t + 1`.** A correct `(n - 1)`-SNI refresh over a finite abelian group is uniform: for each fixed input, each `n - 1` output shares are uniform. The proof is in the lower-bound note, Section 2.2.
- **It is false for `t < n - 1` (D).** For `n = 3`: the gadget `y = (0, r, x_1 - r + x_2 + x_3)` is 1-SNI and not uniform.
- Thus the remark "SNI does not give IOS because SNI does not need uniformity" is correct for `t < n - 1`. For `t = n - 1` the uniformity is automatic.

**(c) "NI is not closed under composition with fan-out."**
Sources for the pattern (V): Belaïd thesis, Section 4.2.3; CS20, Figure 3.
The search found no paper with a *minimal* explicit instance. Two minimal instances (D):

1. `n = 2`, `t = 1`, the ISW AND with the same sharing on its two inputs. The wire `a_0 * a_1` is equal to `a_0` (uniform) when `a = 0`, and it is 0 when `a = 1`. The gadget is 1-SNI; the fan-out breaks 1-probing security.
2. Linear gates only: `n = 2`. Copy `x`. Exchange the two shares of one copy. Then apply the share-wise XOR. The output share `z_0 = x_0 ⊕ x_1` is the secret. All three gadgets are 1-NI.

**(d) Other points that texts do not always write.**

- NI is equivalent to TNI only with probe-able inputs and `t < n` (D).
- A unique smallest simulation set needs the product domain (D).
- Probing security from NI needs uniform sharings that are independent between the inputs (V: CS20).
- Two composition proofs in this area had errors that later papers corrected: the proof for tight private circuits (S) and a proof for quasilinear masking (V). Thus a composition argument that looks simple can be incorrect.

## 9. Relation to this framework

How the definitions of the library agree with the literature:

| Library | Form | Source with the same form |
| --- | --- | --- |
| `Simulatable` | The form Dep, on the full product domain of share tuples | Belaïd thesis, Definition 11 |
| `simulatable_iff_exists_simulator` | The equivalence of Sim and Dep | Belaïd thesis, Lemma 2 |
| `IsNI` | The tight form: at most `|P|` shares of each input | CS20, Definition 3 |
| `IsSNI` | `|P| + |O| ≤ t`, at most `|P|` shares of each input. For more than one output this is the bound for each input, not the MIMO-SNI bound. | CS20, Definition 4 |
| `IsPINI` | `|P| + |A| ≤ t`, a set `B` with `|B| ≤ |P|`. The inputs and the outputs have the same number of shares. | CS20, Definition 5 |
| `IsProbingSecure` | The independence form, with uniform and independent sharings of the inputs | CS21, Definition 11 |

Conventions of the library:

- For a masked circuit, the probes are the wires of the program: the input wires (shares and random values) and the gate wires. Thus the input shares are probe-able, and the condition (b) of Section 1.3 holds.
- An output wire of a circuit is also a wire of the program. A probe set `P` can contain it.

Separations that agree with evaluation in this framework (small parameters):

- NI does not give SNI: `refreshMasks` with 3 shares is NI and not 2-SNI.
- PINI does not give SNI: `xorGadget` with 2 shares is PINI and not 1-SNI.
- SNI does not give PINI: `iswMul` with 2 shares and `domAnd` are 1-SNI and not 1-PINI.
- Probing security does not give NI: `goubinB2A` with 2 bits is 1-probing secure and not 1-NI. The thesis of Pauls gives a proof on paper of the same fact.

Statements from this note that the library does not have:

- NI in the form that is not tight, and its equivalence with `IsNI` with the two conditions.
- The intersection lemma and the smallest simulation set.
- `(d - 1)`-PINI gives `t`-PINI for each `t`.
- MIMO-SNI, O-PINI, `(t, f)`-NI, IOS, and the uniformity of a refresh.
- The uniformity lemma of Section 8 (b).
- The two minimal fan-out instances of Section 8 (c).
- A PINI notion for different numbers of input shares and output shares.
- The second case of Lemma 7 of Bettale, Coron, Zeitoun 2018 as a general notion.

## 10. Items that the search could not confirm

- The definition numbers of the CCS 2016 paper (this note gives the thesis numbers).
- The exact statements of: Belaïd et al. 2016, Definition 7.3, Proposition 7.4, and Lemma 7.5; free-SNI; the theorem for tight private circuits; the theorems of the Crypto 2023 paper; the primary definitions of the robust probing model; the definitions of NIU in the Raccoon paper.
- "Strong PINI": no definition found.
