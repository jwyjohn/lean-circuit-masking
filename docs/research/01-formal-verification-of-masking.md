# Formal verification of masking: proof assistants and tools

Date of the search: 2026-12-27.

This note lists the machine-checked proofs and the automated tools for masking in the probing model.
Its purpose is to show what is done, in which system, and at which level of generality.

## How to read this note

Each item has a label. The label tells how the item was examined.

| Label | Meaning |
| --- | --- |
| **V** | The page or the file was opened and read. |
| **S** | The item comes from a search result, because the primary page refused access. |
| **M** | The item comes from memory. It was not confirmed. |
| **D** | The item is a derivation of this project. “Checked in Lean” refers to the named kernel evidence. |

Limits of the search:

- These hosts refused automated access: the IACR ePrint archive, the TCHES site, HAL, the ACM library, and the Springer pages. Most facts about IACR papers have the label S, or come from arXiv, university servers, or GitHub.
- The search did not build the developments that it read. "No `sorry`" means a text search of the files, not a build.
- The Lean 4 work in this area changes each week. Examine the repositories again before you make a claim of priority.

A second check on 2026-12-27 confirmed these items with the GitHub interface:
the four files of the masking directory of cslib-frontier; the theorem names `iswMul_isTSNI`, `iswRefresh_isTSNI`, `maskedAdd_isTPINI`, and the implications between the notions in `Basic.lean`; the files `BooleanComposition.v` and `ArithmeticComposition.v` of FreeHold; the directory of the DeepMind formalization; the directory `masking-uov` of the repository `coron/lean-proofs`.

## 1. Main results

Three developments from late 2026 change the situation:

1. **cslib-frontier (Lean 4, December 2026)** has a masking library. It proves `iswMul_isTSNI` for each order over each finite commutative ring. It has the notions NI, SNI, and PINI, the implications between them, and composition for fixed wiring patterns.
2. **FreeHold (Rocq, September to December 2026)** has a gate-level probing model with glitches and transitions. It has DOM and HPC gadgets for each order, binary composition theorems, and a compiler theorem for each straight-line circuit over GF(2).
3. **ePrint 2026/2510 (Rocq)** proves that a model of the Jasmin compiler keeps `d`-NI, `d`-SNI, and `d`-PINI. (S)

The search of this project found no earlier machine-checked proof of the following items.

- the conversions of Goubin (B2A or A2B);
- a conversion between Boolean masking and arithmetic masking at a high order;
- a lower bound.

The only Lean code on GitHub that mentions Goubin is this repository. This repository is public, and the code search of GitHub has it in its index.

## 2. Proof assistants

### 2.1 Lean 4

**Iskander and Kirah, the "QANARY" series (April and May 2026, arXiv preprints).** (V)

All papers use Lean 4 with Mathlib. They work at the value level over `ZMod q`, at the first order only. They count preimages and histograms; they do not use `PMF`. They have no gate-level circuit, no glitches, no Boolean masking, and no conversion. The authors give conversions as future work.

| arXiv | Short title | Result |
| --- | --- | --- |
| [2604.18717](https://arxiv.org/abs/2604.18717) | From Finite Enumeration to Universal Proof | For each `q > 0` and each wire function: independence from the value gives equal marginal histograms. Nine theorems about arithmetic masking with two shares. |
| [2604.20793](https://arxiv.org/abs/2604.20793) | Fresh Masking Makes NTT Pipelines Composable | Marginal independence of the butterfly. A composition theorem for each `q` and `k` stages (uniformity of each stage). Full 1-NI is not formalized. |
| [2604.24670](https://arxiv.org/abs/2604.24670) | Cardinality Bounds for Masked Barrett Reduction | An internal wire of Barrett reduction has at most 2 preimages. The paper introduces "PF-PINI". |
| [2604.25878](https://arxiv.org/abs/2604.25878) | Prime-Field PINI | Composition of 2 stages with a new mask between the stages. |
| [2605.02856](https://arxiv.org/abs/2605.02856) | The 1-Bit Barrier is Universal | Composition of `k` stages. Montgomery reduction has the multiplicity 2. |

Notes:

- The authors have seven arXiv papers; five use Lean. The author search of arXiv shows no paper after May 2026. (V)
- **"PF-PINI" is not PINI.** It is a bound on the number of preimages for one secret, one mask, and one wire, at the first order. The authors say that no formal translation between PF-PINI and PINI exists (2605.02856, Section 8). (V)
- Their composition theorems are for linear pipelines of PF-PINI stages only.
- Two of the papers say that SILVER, Coco, and the work of Gigerl et al. have a soundness proof in Isabelle/HOL, and that maskVerif is verified by the EasyCrypt kernel. The README files of SILVER and Coco-Alma and the paper of Gigerl et al. do not mention a proof assistant. **Do not repeat these claims.** (V)

**cslib-frontier, the directory `CslibFrontier/Crypto/Primitives/Masking/` (December 2026).** (V)
<https://github.com/cslib-community/cslib-frontier>

This is a community library on CSLib (Apache-2.0 license; much of it is written with AI agents). The first commit of the masking files is from 2026-12-19.

- **Model.** A gadget is a function from input sharings to a `PMF` over a trace (named wires and an output sharing). The model is not adaptive and has no glitches. It is **not** a gate-level circuit. The shares are in a finite additive commutative group `F`, with `d + 1` shares for each `d`.
- **Notions.** `IsTProbingSecure`, `IsTNI`, `IsTSNI`, `IsTPINI`, for gadgets with one input and with two inputs.
- **Implications.** SNI gives NI. PINI gives NI. SNI gives PINI for gadgets with one input. NI with a uniform sharing gives probing security for `t ≤ d`. PINI does not give SNI (`not_idGadget_isTSNI`).
- **Gadgets for each order.** `maskedAdd_isTPINI`; `iswRefresh_isTSNI` (each finite additive group); `iswMul_isTSNI` (each finite commutative ring); `iswSquare_isTSNI` (refresh, then multiplication); correctness lemmas; a broken multiplier with an attack.
- **Composition.** `comp_tNI_tNI_isTNI`, `comp_tNI_tSNI_isTSNI`, `comp_tSNI_tNI_isTSNI`, `comp_tPINI`, `fanoutWithRefresh_isTSNI`. These are fixed wiring patterns. There is no theorem for an arbitrary circuit.
- **Not in the library.** Goubin, conversions for masking, lower bounds. The adaptive model and the glitch model are a plan (issue 18294).

The same repository has more modules (V, file headers only):

- Netlist modules (`CslibFrontier/Languages/Digital/`): glitch-extended and transition-extended probe supports. `probeCheck_sound` is a certificate checker: it proves, for one instance of a GF(2) netlist, that the joint law of the probed signals does not depend on the secret. This is a check of one instance, not a theorem for each `n`.
- Share conversions for multi-party computation (`Crypto/Protocols/MPC/ABY3/`): B2A and A2B between `BitString k` and `ZMod (2^k)` for each `k`, with a ripple-carry adder. The threat model is the view of a party, not probes on wires. The algorithms are not those of Goubin. This is the nearest Lean algebra for conversions.

**google-deepmind/formal-papers-2023, the directory `arxiv/2303.00580` (December 2026).** (V)
<https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2303.00580>

An AI-generated Lean 4 formalization of the paper of Zaccaria, "The propagation game: on simulatability, correlation matrices, and probing security".

- Model: Boolean only, value level, with correlation matrices and string diagrams.
- Content: an equivalence of four forms of simulatability; two forms of PINI; sequential composition of gadgets; the masked XOR is PINI for each `t`; a refresh with 2 shares; the DOM multiplication with 2 domains is not PINI.
- Not in the formalization: ISW, arithmetic masking.

**Smaller Lean repositories.** (V, README files)

- `kingroryg/low-random-sss`: algebraic lemmas for a probing-resilient Shamir sharing.
- `ivan-fr/crypto-nist-quantum-lean4`: the AND depth of circuits. The README file says that it does not prove probing security.
- `coron/lean-proofs`: a directory `masking-uov`. The search could not read its contents.

### 2.2 Rocq (Coq)

**ePrint 2026/2510, "Secure Compilation of Probabilistic Side-Channel Countermeasures"** (Barthe, Cassiers, Dohmen, Gourjon, Grégoire, and others; IEEE S&P 2027). (S)

- A leakage-preservation relation gives preservation of `d`-probing security, `d`-NI, `d`-SNI, `d`-PINI, and constant time.
- A Rocq proof for a model of the core of the Jasmin compiler, in the value-probing model with glitches.
- "libmasking": gadgets for each order in Jasmin, with correctness proofs in EasyCrypt.
- The artifact repository gave a "not found" error on the date of the search.

**symbiogenesis/FreeHold, the directory `proofs/`.** (V, file headers and theorem statements)
<https://github.com/symbiogenesis/FreeHold/tree/main/proofs>

A part of a hardware project of one account. The search found no paper.

- `ProbingModel.v`: gate-level circuits with registers; stable, glitch, and transition observations; a counting probability; NI, SNI, PINI, and "StrongPINI". Theorems: SNI gives NI; PINI gives NI; a copy gadget that is PINI and not SNI; sequential and parallel composition of PINI gadgets; composition of SNI with NI; each linear gadget is PINI.
- `BooleanComposition.v`: GF(2) only, each order, with glitches. The DOM AND gadget is SNI and PINI. The HPC1 and HPC2 AND gadgets are PINI and SNI. **Each well-formed straight-line circuit over GF(2), compiled with these gadgets, is PINI for each `d`.** Instances: the Keccak χ function and an AES S-box.
- `ArithmeticComposition.v`: additive sharing over `Z/pZ` and a refresh pipeline with `k` stages. It is algebraic, not a netlist.
- Not in the development: ISW by name, Goubin, conversions.

### 2.3 EasyCrypt

- Barthe et al., "Verified Proofs of Higher-Order Masking" (Eurocrypt 2015). A tool on the EasyCrypt framework. Fixed orders only. (V through a later paper)
- Barthe et al., "Strong Non-Interference and Type-Directed Higher-Order Masking" (CCS 2016). Search results say that the SNI proofs of the multiplication and of the refresh are machine-checked in EasyCrypt for each `t` (S). The thesis of Belaïd says the same (V, see the note on security notions). The search did not find the proof scripts.

### 2.4 Other systems

- **Lilac (a logic on paper).** Kura and Takashima, [arXiv:2605.23316](https://arxiv.org/abs/2605.23316) (V). Proof rules for `t`-NI and `t`-SNI. The ISW multiplication is `t`-SNI for each `t`, on paper. An implementation in a proof assistant is future work (Section IX).
- **Isabelle/HOL, HOL4, F\*, Agda:** nothing found.

## 3. Found and not found

| Item | Result | Evidence |
| --- | --- | --- |
| Goubin B2A: `r ↦ (x ⊕ r) - r` is affine over GF(2), for each word size | **Not found**, except in this repository | A code search for "Goubin" in Lean, Rocq, Isabelle, EasyCrypt, and F\* files. CheckMasks uses the affine property as a trusted rewrite rule (V). The thesis of Pauls gives a proof on paper that the Goubin B2A is probing secure and not NI (V). Coco examines the 16-bit instance only (V). |
| Goubin A2B | **Not found** | The same searches. |
| A high-order conversion for each `n` | **Not found** | CheckMasks: `n = 2` to `5` only. Coco: order 2 at 4 bits. |
| ISW multiplication, `t`-SNI for each `n` | **Found** | Lean 4: cslib-frontier (V). EasyCrypt: Barthe et al. 2016 (S). Rocq: DOM and HPC gadgets over GF(2) with glitches (V). |
| Composition theorems for arbitrary gadgets | **Found in part** | Binary patterns: cslib-frontier, FreeHold, the DeepMind formalization (V). A full circuit: FreeHold, for GF(2) and its gadget set (V). **Not found:** a theorem for an arbitrary graph of NI, SNI, or PINI gadgets over a general share group. |
| Implications between the notions | **Found** | cslib-frontier and FreeHold (V). |
| A lower bound | **Not found** | The developments have attack witnesses only. |

## 4. Automated tools

All tools work with a fixed number of shares.

| Tool | Model | What it examines | Limits; arithmetic and conversions |
| --- | --- | --- | --- |
| maskVerif (ESORICS 2019) | Probing, with glitches and transitions | Probing security, NI, SNI at a fixed order | Symbolic; sound, not complete (S). It gives false alarms for an arithmetic B2A. Pauls added rules for the first-order B2A of Goubin and of Coron (V). |
| scVerif (TCHES 2021) | A detailed leakage model for a processor | Probing security and NI of executable code | It uses maskVerif (V). |
| CheckMasks (Coron, ACNS 2018) | Probing | `t`-SNI of a refresh, a multiplication, and a high-order B2A | Enumeration, exponential in `n`. **B2A for `n ≤ 5`** (88 hours for one case with `n = 5`). The word size is symbolic, through trusted rewrite rules (V). |
| Coco and Coco-Alma (USENIX Security 2021; Gigerl, Primas, Mangard, ACNS 2023) | Netlists of hardware and processors, with glitches and transitions | Probing security at a fixed order, bit level, with a SAT solver | Sound, not complete. Goubin B2A at 16 bits. Coron A2B at 4 and 16 bits (first order) and **at 4 bits (second order)**. A B2A modulo 257. A table A2B (V). |
| IronMask | Probing and random probing; glitches and transitions as options | NI, SNI, PINI, IOS, and the random probing notions | Fixed `n`. Arithmetic gadgets over a prime field. No conversion seen (V). |
| SILVER | Standard and robust probing | Probing security, NI, SNI, PINI, uniformity; exact, with decision diagrams | Verilog netlists, fixed order, bit level (V). |
| VERICA | Probing with glitches, and faults | NI, SNI, PINI, and fault notions | No transitions (V). |
| Prover (Zhou, Chen, Fan; ePrint 2024/1202) | As SILVER | SILVER with reduction rules for larger designs | (S) |
| fullVerif and MATCHI (Cassiers et al.) | Robust probing | A composition check: the PINI wiring of a netlist | The tool assumes that the leaf gadgets are secure (V). |
| INDIANA (Eurocrypt 2025) | Probing with glitches, and random probing | Probing security by indistinguishability | (S) |
| aLEAKator (arXiv 2512.07520) | Robust 1-probing | First-order masked software on processor netlists | First order only (V). |
| VRAPS, STRAPS | Random probing | Failure probabilities of small gadgets | Small circuits (S). |
| eVer (ePrint 2026/208) | Probing | Probing security, NI, SNI, and correctness for additive, inner-product, polynomial, and code-based masking | Fixed parameters (V). |
| HOME, QMVerif | Probing, software | Masked arithmetic programs with conversion benchmarks | See the note on conversions. |

Summary for conversions:

- The largest conversion that a tool examined is **`n = 5` shares** for a high-order B2A (CheckMasks, with the affine property of Goubin as a trusted rule), and **the second order at 4 bits** for a gate-level A2B (Coco).
- No tool gives a result for each `n`.
- No tool has a machine-checked soundness proof.

Two corrections to common lists:

- The tool "Prover" is by Zhou, Chen, and Fan. The tool PROLEAD_SW is by Zeitschner, Müller, and Moradi.
- The thesis that extends maskVerif is: Pajam Pauls, "Extending MASKVERIF to Advanced Masking Schemes", master's thesis, Universität zu Lübeck, 2023. (V)

## 5. Other Lean 4 libraries

- **CSLib** (<https://github.com/leanprover/cslib>) (V).
  - `Cslib/Computability/Circuit/`: straight-line programs over a signature, circuits, composition, depth, and results for Boolean circuits.
  - `Cslib/Crypto/`: negligible functions, generators, perfect secrecy, secret sharing (Shamir), commitments, statistical distance.
  - CSLib has no masking content. All masking content is in cslib-frontier.
- **VCVio** (<https://github.com/Verified-zkEVM/VCVio>) (V): oracle computations, a relational program logic, and a leakage module with trace non-interference. No masking gadgets.
- **ArkLib**, **clean**, **SampCert**, **sparkle**: no masking content (V, README files).
- **Mathlib**: the `PMF` type and its monad.

## 6. Changes in 2025 and 2026

- **Lean 4.** Before April 2026 the search found no Lean work on masking. In eight months there are three: Iskander and Kirah, cslib-frontier, and the DeepMind formalization. Most of this work is written with AI tools.
- **Rocq.** ePrint 2026/2510 moves the masking work of the group of Barthe to the level of compiler preservation (S). FreeHold has glitch-robust Boolean gadgets for each order (V).
- **Logic.** Kura and Takashima give a proof method with conditional independence (V).
- **Tools.** MATCHI, INDIANA, eVer, aLEAKator, Prover. The direction is robust models and composition notions, with a fixed `n`.

## 7. Summary table

| Work | Year | System | Model | Notions | Generality |
| --- | --- | --- | --- | --- | --- |
| Barthe et al. (Eurocrypt 2015) | 2015 | A tool on EasyCrypt | Probing, value level | `t`-probing, NI | Fixed orders |
| Barthe et al. (CCS 2016) | 2016 | EasyCrypt and maskComp | Probing, value level | NI, SNI | Each `t` for multiplication and refresh (S) |
| Iskander, Kirah (5 papers) | 2026 | Lean 4, Mathlib | Value level over `Z_q`, counting | Histogram independence, PF-PINI | Each `q`; first order only |
| Kura, Takashima | 2026 | Lilac (paper) | Probabilistic programs | NI, SNI | Each `t`, on paper |
| cslib-frontier, masking | 2026 | Lean 4, Mathlib, CSLib | `PMF` traces, no glitches | Probing, NI, SNI, PINI | Each order; each finite group or commutative ring |
| cslib-frontier, netlists | 2026 | Lean 4 | GF(2) netlists, glitch and transition probes | Probing security by certificate | One instance at a time |
| DeepMind, arXiv 2303.00580 | 2026 | Lean 4, CSLib | Boolean, value level | Simulatability, PINI | Each `t` for XOR and composition |
| ePrint 2026/2510 | 2026 | Rocq, EasyCrypt, Jasmin | Value probing with glitches | Preservation of probing security, NI, SNI, PINI | Each order (S) |
| FreeHold | 2026 | Rocq | Gate level, glitches, transitions | Probing, NI, SNI, PINI | Each order; GF(2) gadgets and circuits |

## 8. Gaps: no machine-checked proof found

1. **Corrected:** Goubin B2A has the affine property in the second argument and order-one probing security at every width. The negative order-one NI result assumes at least two bits (D, checked in Lean by `goubinPhi_isXorAffine`, `goubinB2A_isProbingSecure` and `goubinB2A_not_isNI`).
2. **Goubin A2B:** correctness or security.
3. **A high-order conversion** for each `n` and `k`: Coron, Großschädl, Vadnala 2014; Coron 2017; Bettale, Coron, Zeitoun 2018; a B2A for a prime modulus; a table A2B.
4. **A mixed word-level model:** one circuit model in which the same wires carry XOR and addition modulo `2^k`, with the probing notions. The other models use one group, or they put GF(2) and `Z/p` in different files.
5. **A general composition theorem** for an arbitrary graph of NI and SNI gadgets (with the position of the refresh gadgets), or of PINI gadgets, over a general share group.
6. **A lower bound:** the randomness of a multiplication or of a refresh, a gate count, a share count, or the optimality of a gadget.
7. **Cost theorems:** exact gate counts and randomness counts of gadgets, as theorems adjacent to the security proofs.
8. **In Lean 4:** adaptive probing, and NI, SNI, PINI with glitches or transitions for gadgets of each order.
9. **A refinement link** from a value-level arithmetic gadget to a gate-level netlist.
10. **The soundness of an automated tool** in a proof assistant.
11. **Reductions for random probing and noisy leakage** at a general order.
12. **A relation between PF-PINI and PINI.**

The search of this project found no earlier machine-checked results for items 1, 2, 3 and 6.

## 9. Relation to this framework

| Property | This framework | cslib-frontier (masking) | FreeHold |
| --- | --- | --- | --- |
| System | Lean 4, Mathlib, CSLib | Lean 4, Mathlib, CSLib | Rocq |
| Circuit model | Gate-level straight-line programs (CSLib `Program`) with a builder | A function to a `PMF` over traces | Gate-level circuits with registers |
| Probability | Counting on nonempty finite spaces. `SameDist` has a decision procedure given finite enumerations and decidable equality on results. | `PMF` | Counting |
| Share structure | Words of `k` bits with XOR **and** addition on the same wires; bits; `ZMod q` | One finite group or ring | GF(2); `Z/pZ` in a different file |
| Notions | Probing, NI, SNI, PINI | Probing, NI, SNI, PINI | Probing, NI, SNI, PINI, with glitches and transitions |
| Conversions | Two-share Goubin B2A and A2B at order one. BCZ correctness and SNI at order `n - 1` for `n ≥ 1`. | None | None |
| Cost theorems | Gate counts, declared random inputs, depth over all gates and peak live wires in program order | None | None |
| Glitches and transitions | None | None (a plan) | Yes |

Thus the items 1 to 4 and 7 of Section 8 are the area where this framework is different.
The ISW multiplication and the implications between the notions are **not** new in Lean 4: cslib-frontier has them in a different model.
The README file of this repository gives the proof status of each part.
