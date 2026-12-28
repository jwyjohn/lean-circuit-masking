# A Lean 4 framework for masked circuits in the probing model

Technical report on the library `lean-circuit-masking`.

| Item | Value |
| --- | --- |
| Date | 2026-12-28 |
| Lean source | Round 3 of `integration/all`, including B3 and Joined3 |
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Dependencies | Mathlib `v4.37.1`, CSLib `v4.37.1` |
| Audit | 10,989 constants examined, 0 with `sorry`, 0 with another forbidden axiom |

## Reading the report

- The names of the library are in the namespace `Masking`. For example, `IsNI` is `Masking.IsNI`. Some names have one more part: `Gadget.obs` is `Masking.Gadget.obs`, `MaskedCircuit.toGadget` is `Masking.MaskedCircuit.toGadget`, and `BCZ.Request` is `Masking.BCZ.Request`. A code block has the short name of the source, for example `def obs`.
- Sections 2 through 9 quote source declarations in their local namespaces. Theorem statements stop before the proof. Section variables apply throughout the corresponding excerpts. See the [index](theorems.md) for files and fully qualified names relative to `Masking`.
- **Proved** means that the Lean kernel checked the theorem. The results in Sections 2 through 9 are library proofs unless explicitly labelled as tests, evaluations, scratch checks or comparisons.
- **Evaluated** means that the Lean evaluator computed a result for fixed small parameters. An evaluation is not a proof.
- **Checked in scratch** refers to applications of public results in a local Lean file. Appendix A gives the checked expressions and their assumptions.
- `n` is the number of shares, `k` is the word size in bits, and `t` is the order.
- The [theorem index](theorems.md) lists 512 library results and 20 test theorems with their axioms.

| Question | Report sections |
| --- | --- |
| What does a probe reveal? | [Circuit model](#2-the-circuit-model), [counting](#3-counting-semantics), [security notions](#4-encodings-and-security-notions) |
| How do security guarantees compose? | [Relations and composition](#5-relations-and-composition), [simulation and order](#96-simulation-order-and-fan-out), [networks and labels](#97-composition-beyond-two-stages) |
| Which circuits have proofs? | [Base gadgets](#6-the-gadgets), [negative results](#7-negative-results), [proof ideas](#8-proof-ideas), [further conversions](#98-further-conversion-circuits) |
| How much randomness or computation is needed? | [Cost measures](#91-general-measures), [bounds](#95-lower-bounds), [two-share conversions](#911-fresh-randomness-and-gate-counts-for-two-shares), [four-share refresh](#912-four-share-refresh) |
| What changes under other leakage models? | [Extended probes](#99-extended-probes-and-registers), [random probing](#910-random-probing), [limits](#12-limits-of-the-model) |
| How can results be checked? | [Verified decisions](#913-verified-decisions), [joined theorems](#914-results-that-connect-the-constructions), [review tests](#915-evidence-from-the-reviews), [trust](#10-trust), [reproduction](#14-how-to-reproduce-the-results) |

## Abstract

Masking divides each secret value into random shares.
An adversary who reads a small number of wires must learn nothing about the secret.
This report describes a Lean 4 library for masked circuits in the probing model.
The library has a semantic model (gadgets) and a syntactic model (straight-line programs of CSLib).
It defines probing security, NI, SNI, and PINI with natural numbers only, without real numbers and without measure theory.
It proves composition rules for networks and for interfaces with different share counts.
It covers refresh, multiplication and conversions in both directions. For example, the
Boolean to arithmetic conversion of Bettale, Coron and Zeitoun (BCZ) satisfies SNI at
order `n - 1` for every `n ≥ 1` and every width. Separate models treat extended probes
and independent random leaks. The library proves randomness and gate lower bounds,
constructs circuits attaining several minima and verifies executable decisions.
Each theorem uses at most the axioms `propext`, `Classical.choice`, and `Quot.sound`.

## 1. Problem and contribution

### 1.1 The problem

A device that computes with a secret can leak the values on its wires.
Masking is a protection against this leakage.
It replaces a secret `s` with `n` shares.
In Boolean masking, `s` is the XOR of the shares.
In arithmetic masking, `s` is the sum of the shares modulo `2 ^ k` or a specified modulus.
The circuit computes on the shares and may use fresh random values.

In the probing model, the adversary selects at most `t` wires and sees their values.
The circuit is secure if the distribution of these values does not depend on the secret.

Two facts make proofs about masking difficult:

1. The number of probe sets increases quickly with the size of the circuit. A proof by enumeration covers only a fixed and small `n`.
2. Probing security is not closed under composition. The notions NI, SNI, and PINI are sufficient for composition, each with its own conditions on the wiring. They give probing security if the encoding is also private for the order.

A conversion between Boolean masking and arithmetic masking adds a third difficulty.
The same wires carry XOR and addition modulo `2 ^ k`. These two operations are linear over different structures.

### 1.2 The contribution

The library gives these items:

- **One model for mixed circuits.** The same word-level circuit has XOR gates and addition gates.
- **Definitions of the security notions by counting.** They use counts of random values. They are decidable when the types are finite and have a decidable equality (Section 3).
- **Relations and composition theorems** for gadgets with arbitrary finite randomness.
- **Concrete programs.** Sections 6 to 8 give base circuits, negative results and proof methods.
- **Costs and further results.** Section 9 covers lower bounds, simulation, networks, conversions, extended probes, random probing, exact minima and verified decisions. B2A means Boolean to arithmetic conversion. A2B means the reverse direction.
- **An audit program** that examines the axioms of the library.

Section 11 compares these items with other work.

### 1.3 Size of the library

There are 207 files under `Masking/` and the root module `Masking`, hence 208 library modules.
The counts below include subdirectories. Section 10 gives the two test groups.

| Directory under `Masking/` | Contents | Modules |
| --- | --- | --- |
| Foundations | Counting, XOR-affine functions, borrow chains | 3 |
| Circuit | Gate bases, builder, masked circuits, execution rules | 4 |
| Security | Gadgets, simulation, composition and share domains | 22 |
| Composition | Networks and wiring conditions | 8 |
| Complexity | Cost measures, recurrences and minima | 4 |
| Gadgets | Circuits, conversions and proofs | 55 |
| LowerBounds | Refresh, addition, conversion and multiplication | 18 |
| Robust | Extended observations, registers and composition | 15 |
| RandomProbing | Failure sets, probabilities and exact counts | 7 |
| Tools | Verified decisions | 8 |
| Explore | Conversions, A2B gate bounds, four-share refresh and combined results | 63 |

## 2. The circuit model

The model has two levels.

- A **gadget** is the semantic level. Each wire is a function of the shares and of the random values. All security notions are properties of a gadget.
- A **masked circuit** is the syntactic level. It is a straight-line program with a layout. The function `toGadget` gives its gadget.

### 2.1 Gadgets

```lean
-- Masking/Security/Gadget.lean
structure Gadget (ι κ : Type*) (nI nO : ℕ) (V R W : Type*) where
  /-- The value of a wire, as a function of the input shares and of the randomness. -/
  wire : W → (ι → Fin nI → V) → R → V
  /-- The wire that carries share `j` of output `k`. -/
  out : κ → Fin nO → W
```

- `ι` is the index type of the input sharings. Each input sharing has `nI` shares.
- `κ` is the index type of the output sharings. Each output sharing has `nO` shares.
- `V` is the type of the values, `R` is the type of the randomness, and `W` is the type of the wires.

The adversary sees the function `obs`:

```lean
-- Masking/Security/Gadget.lean
def obs (G : Gadget ι κ nI nO V R W) (P : Finset W) (x : ι → Fin nI → V) (r : R) : P → V :=
  fun w => G.wire w.1 x r
```

This is a labelled joint observation on one tape. Output positions can name the same wire.
The set of observed wires removes duplicates. The budgets below still count requested
positions or indices as specified by each definition.

The file also defines these operations on gadgets:

| Operation | Meaning |
| --- | --- |
| `Gadget.output` | The values of the output shares. |
| `Gadget.outWires O` | The wires of a set `O` of pairs (output, share index). |
| `Gadget.outWiresAt A` | The wires of all output shares that have an index in `A`. |
| `Gadget.comp G₂ G₁` | Sequential composition. The outputs of `G₁` are the inputs of `G₂`. The two random sources are independent. |
| `Gadget.par G₁ G₂` | Parallel composition on disjoint inputs with independent random sources. |
| `Gadget.mapInputs f` | A new index for the inputs. If `f` is not injective, this is fan-out. |
| `Gadget.comapOutputs f` | A selection of the outputs. |
| `Gadget.wiring` | The gadget that has only its input wires. |

### 2.2 Gate bases

`Masking/Circuit/Basis.lean` defines three gate bases as signatures of CSLib.

| Basis | Values | Operations |
| --- | --- | --- |
| `boolSignature`, `boolInterp` | `Bool` | `const`, `not`, `xor`, `and` |
| `wordSignature k`, `wordInterp k` | `BitVec k` | `const`, `not`, `neg`, `shl`, `shr`, `xor`, `and`, `or`, `add`, `sub` |
| `modSignature q`, `modInterp q` | `ZMod q` | `const`, `neg`, `add`, `sub`, `mul` |

Examples include the bit circuit `domAnd`, the word circuit `goubinB2A` and
modular multiplication over `ZMod q`. Other signatures add registers or table operations.

The functions `WordOp.IsXorAffine` and `WordOp.IsAddAffine` give a Boolean flag for each operation.
`IsXorAffine` is true for `const`, `not`, `shl`, `shr`, and `xor`.
`IsAddAffine` is true for `const`, `neg`, `shl`, `add`, and `sub`.
The flags classify symbols. `MaskedCircuit.isXorAffineObs` proves that a zero XOR nonlinear
count suffices for XOR-affine wire observations. The converse can fail. At width one
subtraction computes XOR and still has a negative XOR-affine flag.

### 2.3 The builder

A program of CSLib is a dependent type: an argument of gate `j` is a circuit input or a gate before gate `j`.
To write such a program directly needs a proof for each gate.
The builder in `Masking/Circuit/Builder.lean` removes these proofs from the definition of a circuit.

- A wire identifier is a natural number (`WireId := ℕ`). The circuit inputs come first and the gates follow.
- `BuildM σ inputCount` is a state monad. Its state has the program, the number of gates, the flag `ok`, and the number of random values.
- `emit` adds one gate. Invalid arguments, a wrong arity in `emitL` or a failed `getWire` lookup clear `BuildState.ok`. Returning a list of identifiers alone does not check them.
- `freshRand base` allocates the next random input. It returns the identifier `base + nextRand` and increases the counter `nextRand` by one. It adds no gate. In the standard layout with `m` input sharings of `nI` shares, the base must be `m * nI`, which is `randId m nI 0`.
- `Word.psi a b` adds the two gates of `(a ⊕ b) - b`.

Thus the builder is total, and the validity of a circuit is one Boolean check (`buildOk`).
The check has four conditions:

1. The flag `ok` is `true`.
2. The allocation counter `nextRand` is equal to the declared number `randCount`.
3. The program returns `o` lists, and each list has `nO` identifiers.
4. Each returned identifier refers to a wire.

For example, `goubinB2A_buildOk` proves that the conversion passes this check.

The check does not examine the source of a wire. With one share and base zero,
`freshRand 0` returns the share identifier. The check accepts the program and
its output copies the share. This is a kernel proof in
`MaskingTest.Review.X1.counter_only`. The security theorems concern the circuit
that the program actually produces.
But the base in the definition of a circuit is a part of the text that a reader must examine.

`Masking/Circuit/Execution.lean` has the rules for proofs about builder programs.
The structure `Word.Step s t g r d` says that a part of the program adds `g` gates, uses `r` random values, adds `d` gates that do not have the flag `IsXorAffine`, and does not change the value of an existing wire.

### 2.4 Masked circuits

```lean
-- Masking/Circuit/Masked.lean
structure MaskedCircuit (σ : Signature.{0}) (ι κ : Type*) (nI nO : ℕ) where
  /-- The number of circuit inputs. -/
  inputCount : ℕ
  /-- The number of random values. -/
  randCount : ℕ
  /-- The number of gates. -/
  size : ℕ
  /-- The straight-line program. -/
  program : Program σ inputCount size
  /-- The source of each circuit input: one share of one input sharing, or one random value. -/
  src : Fin inputCount → (ι × Fin nI) ⊕ Fin randCount
  /-- The wire that carries share `j` of output `k`. -/
  out : κ → Fin nO → Option (Wire inputCount size)

def toGadget [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V) :
    Gadget ι κ nI nO V (Fin c.randCount → V) (Option (Wire c.inputCount c.size)) where
  wire w x r := c.wireValue I x r w
  out := c.out

def WellFormed (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  ∀ k j, (c.out k j).isSome

def Complete (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  Function.Surjective c.src
```

- Probes can select a program input, the result of any gate or a constant wire.
- `WellFormed` says that each output share is a wire of the program. It says nothing about the inputs.
- `Complete` says that each share and each random value occurs as a program input. A general layout may omit or repeat a source.
- The wire type is an `Option`. The wire `none` has the constant value `default`. It is the result of a reference to a wire that does not exist. A probe on it gives no information.
- `MaskedCircuit.build` makes a circuit from a builder program with a standard layout. Share `j` of input `i` has the identifier `nI * i + j`. Random value `q` has the identifier `m * nI + q` for `m` input sharings.
- `MaskedCircuit.wellFormed_of_buildOk` proves that a program that passes the check gives a well-formed circuit.
- `MaskedCircuit.complete_build` proves that each circuit that `MaskedCircuit.build` makes is complete.

## 3. Counting semantics

For probability statements the random tape is uniform on a nonempty finite type `R`.
If `R` is not empty, the probability of a value `v` is a number of random values divided by the size of `R`.
The library compares these fractions after a multiplication by the two sizes.
Then each statement is an equation between natural numbers.

```lean
-- Masking/Foundations/Count.lean
def count [Fintype R] [DecidableEq Ω] (f : R → Ω) (v : Ω) : ℕ :=
  (Finset.univ.filter fun r => f r = v).card

def SameDist [Fintype R] [Fintype R'] [DecidableEq Ω] (f : R → Ω) (g : R' → Ω) : Prop :=
  ∀ v, count f v * Fintype.card R' = count g v * Fintype.card R

def IsUniform [Fintype R] [Fintype Ω] [DecidableEq Ω] (f : R → Ω) : Prop :=
  ∀ v, count f v * Fintype.card Ω = Fintype.card R
```

Reasons for this choice:

1. **The definitions are elementary.** A reader can check them without knowledge of measure theory.
2. **The notions are decidable for finite types.** The library has a `Decidable` instance for each notion. Each instance has type class hypotheses. For example, the instance for `IsNI` needs a finite type of input sharings, of values, of random values, and of wires, and a decidable equality for the input sharings, the values, and the wires. Thus Lean can evaluate a notion for a small gadget.
3. **Equal distributions on one domain give a bijection.** The theorem `SameDist.exists_equiv` is the most important tool of the security proofs. Its two functions have the same finite domain `R`:

```lean
-- Masking/Security/Simulatable.lean
theorem SameDist.exists_equiv {f g : R → Ω} (h : SameDist f g) :
    ∃ e : R ≃ R, ∀ r, g (e r) = f r

theorem sameDist_of_equiv {R' : Type*} [Fintype R'] {f : R → Ω} {g : R' → Ω}
    (e : R ≃ R') (h : ∀ r, g (e r) = f r) : SameDist f g
```

For two different domains, equal distributions do not give a bijection, because the sizes can be different.

The definitions have a limit for empty sample spaces:

- If one sample space is empty, both products in `SameDist` are zero. Thus `SameDist.trans` has the hypothesis `[Nonempty R']` for the middle space. See `MaskingTest.Review.X1.empty_middle`.
- A general `Gadget` can have an empty type `R`. Then all counts are zero, and `IsUniform`, `IsProbingSecure`, and `Implements` are true without content.
- The gadget of a masked circuit does not have this problem. `MaskedCircuit.toGadget` has the hypothesis `[Inhabited V]`, and its randomness type is `Fin c.randCount → V`. This type is not empty when `V` is not empty.
- `IsProbingSecure` is also true without content for a secret that has no sharing. The theorems `xorEncoding_isSurjective` and `addEncoding_isSurjective` prove that each secret has a sharing for `n + 1` shares.

## 4. Encodings and security notions

### 4.1 Encodings

```lean
-- Masking/Security/Encoding.lean
structure Encoding (n : ℕ) (V : Type*) where
  /-- The secret value of a tuple of shares. -/
  decode : (Fin n → V) → V

def IsPrivate [Fintype V] [DecidableEq V] (enc : Encoding n V) (t : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card ≤ t → ∀ s s' : V,
    SameDist (fun x : enc.Sharing s => T.restrict x.1) (fun x : enc.Sharing s' => T.restrict x.1)
```

`enc.Sharing s` is the type of the share tuples that decode to `s`.

| Encoding | Secret | Privacy theorem |
| --- | --- | --- |
| `xorEncoding n k` | XOR of `n` words of `k` bits | `xorEncoding_isPrivate (n k : ℕ) : (xorEncoding (n + 1) k).IsPrivate n` |
| `addEncoding n V` | Sum of `n` values in `V` | `addEncoding_isPrivate (n : ℕ) (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] : (addEncoding (n + 1) V).IsPrivate n` |
| `boolEncoding n` | XOR of `n` bits | `boolEncoding_isPrivate (n : ℕ) : (boolEncoding (n + 1)).IsPrivate n` |

The bound for the XOR encoding is exact for words that are not empty:

```lean
-- Masking/Security/Encoding.lean
theorem xorEncoding_not_isPrivate (n k : ℕ) (hk : 0 < k) :
    ¬ (xorEncoding (n + 1) k).IsPrivate (n + 1)
```

### 4.2 Simulation without a simulator

```lean
-- Masking/Security/Simulatable.lean
def AgreeOn (S : ι → Finset (Fin n)) (x x' : ι → Fin n → V) : Prop :=
  ∀ i, ∀ j ∈ S i, x i j = x' i j

def Simulatable [Fintype R] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) : Prop :=
  ∀ x x', AgreeOn S x x' → SameDist (obs x) (obs x')
```

An observation is simulatable from the shares in `S` if two inputs that agree on `S` give the same distribution.
The usual definition uses a simulator. For an inhabited type `V`, the library proves that the two forms are equivalent:

```lean
-- Masking/Security/Simulatable.lean
theorem simulatable_iff_exists_simulator [Inhabited V] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔
      ∃ sim : ((i : ι) → S i → V) → R → Ω,
        ∀ x, SameDist (obs x) (sim fun i j => x i j.1)
```

The simulator puts the value `default` in the shares that it does not get. Then it runs the gadget.
It samples a fresh tape of type `R`. The theorem puts no bound on the cost of this function.
The simulation is perfect: the two distributions are equal.
The quantification covers all share tuples across all secrets.
The published form of this equivalence is Lemma 2 of the thesis of Belaïd (research note 03, label V).

### 4.3 Correctness and the four notions

All definitions are in `Masking/Security/Notions.lean`.

```lean
def Implements (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, encOut.decode (G.output x r k) = f (fun i => encIn.decode (x i)) k
```

The definitions after `Implements` are in a section with the variables `[Fintype R] [DecidableEq V] [DecidableEq W]`. A definition has only the variables that it uses. `Implements` is before this section.

Correctness fixes the decoded result for every tuple and tape. An output distribution
requires a separate proof.

**Probing security.** With a surjective decoder and nonempty randomness, each input
is sampled independently and uniformly from the fibre of its secret. The gadget tape
is independent of these choices. Privacy compares the laws of selected coordinates
across secrets. It does not prescribe a particular marginal law.

```lean
def IsProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (enc : Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.obs P (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.obs P (fun i => (p.1 i).1) p.2)
```

**Non-interference (NI).** Each set `P` of at most `t` wires is simulatable from at most `|P|` shares of each input.

```lean
def IsNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs P) S
```

**Strong non-interference (SNI).** Output requests in `O` consume the total budget.
Only probes in `P` increase the allowance for each input.

```lean
def IsSNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P ∪ G.outWires O)) S
```

**Probe-isolating non-interference (PINI).** The simulation uses share indices. The indices are the same for all inputs.

```lean
def IsPINI [Fintype κ] (G : Gadget ι κ n n V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ B : Finset (Fin n),
      B.card ≤ P.card ∧ Simulatable (G.obs (P ∪ G.outWiresAt A)) (fun _ => A ∪ B)
```

Points to know when you compare these definitions with a paper:

- `IsNI` is the tight form. Its bound is `P.card`. Research note 03 §1.3 records the name TNI for this form (V).
- In `IsSNI`, the bound is for each input. It is not a bound for all inputs together.
- `P` can contain an output wire. In `IsSNI` and `IsPINI`, such a probe counts as an internal probe.
- `IsPINI` needs the same number of shares for the inputs and for the outputs.
- `t` can be larger than the number of shares. The share-wise gadgets are NI and PINI for each `t`. This does not give probing security for each `t`, because the encoding must also be private for `t`. For example, `xorGadget 2 1` is PINI for the order 3 and not probing secure for the order 2 (evaluated).

Research note 03 (Section 9, label V) matches NI, SNI and PINI to Definitions 3 to 5
of Cassiers and Standaert 2020. It matches probing security to Definition 11 of
Cassiers and Standaert 2021.

## 5. Relations and composition

### 5.1 Relations between the notions

The theorems are in `Masking/Security/Relations.lean`.

| Theorem | Statement |
| --- | --- |
| `IsSNI.isNI` | SNI gives NI for the same order. |
| `IsPINI.isNI` | PINI gives NI for the same order (`[Fintype κ]`). |
| `IsNI.isProbingSecure` | NI and a private encoding give probing security. |
| `IsSNI.isProbingSecure` | SNI and a private encoding give probing security. |
| `IsNI.mono`, `IsSNI.mono`, `IsPINI.mono`, `IsProbingSecure.mono` | Each notion for the order `t` gives the notion for each order `t' ≤ t`. |
| `isNI_zero`, `isSNI_zero` | Each gadget is NI and SNI for the order zero. |
| `IsSNI.simulatable_outputs` | For an SNI gadget, at most `t` output shares are simulatable from no input share. |
| `isNI_of_share_local`, `isPINI_of_index_local` | Sufficient local conditions for NI and for PINI, for each order. |
| `isSNI_one_of_wire`, `isProbingSecure_one_of_wire` | Conditions on each wire that are sufficient for the order one. |

```lean
theorem IsNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t
```

### 5.2 Separations

The gadget theorems of Section 6 and Section 7 give these separations.
Each row follows from the named theorems at the indicated parameters.

| Claim | Witness | Hypotheses |
| --- | --- | --- |
| NI does not give SNI | `refreshMasks_isNI`, `refreshMasks_three_not_isSNI` | `1 ≤ k` |
| PINI does not give SNI | `xorGadget_isPINI`, `xorGadget_not_isSNI` | `1 ≤ n`, `1 ≤ k` |
| SNI does not give PINI | `iswMul_isSNI`, `iswMul_not_isPINI`, `domAnd_isSNI`, `domAnd_not_isPINI` | ISW requires `2 ≤ n` and `1 ≤ k`. The DOM result has no parameters. |
| NI does not give PINI | The row before, with `IsSNI.isNI` | As before |
| Probing security does not give NI | `goubinB2A_isProbingSecure`, `goubinB2A_not_isNI` | `2 ≤ k` |

The separation of SNI and PINI uses gadgets with two input sharings.
For gadgets with one input sharing and one output sharing at a common share count,
SNI gives PINI (Goudarzi, Prest, Rivain and Vergnaud, Section 3.3, research note 03, label V).
cslib-frontier has a result for gadgets with one input (research note 01, label V).
`IsSNI.isPINI` here assumes at most one input and at most one output, with a common share count.

### 5.3 Composition

The theorems are in `Masking/Security/Composition.lean`.
All of them are about the semantic operations on gadgets of Section 2.1.

**Sequential composition through one sharing.** The next four theorems require
`[Unique κ]`. The two stages use independent random tapes.

```lean
theorem IsNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsNI G₁ t) : IsNI (G₂.comp G₁) t

theorem IsSNI.comp_isNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsNI G₁ t) :
    IsSNI (G₂.comp G₁) t

theorem IsSNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsSNI G₁ t) : IsSNI (G₂.comp G₁) t

theorem IsNI.comp_isSNI_tight [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsSNI G₁ t)
    (P₁ : Finset W₁) (P₂ : Finset W₂) (hP : P₁.card + P₂.card ≤ t) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P₁.card) ∧
      Simulatable ((G₂.comp G₁).obs (P₁.disjSum P₂)) S
```

`IsNI.comp_isSNI_tight` is about two probe sets: `P₁` on the first gadget and `P₂` on the second gadget.
If `P₁.card + P₂.card ≤ t`, the simulation uses at most `P₁.card` shares of each input.
Both stages count towards the total probe budget.

**Fan-out with a refresh.** The gadget `G` has two input sharings. The first one is `x`, and the second one is the output of `Rf` on `x`.

```lean
theorem IsNI.comp_refresh
    {G : Gadget (Unit ⊕ Unit) κ n nO V R₂ W₂} {Rf : Gadget Unit Unit n n V R₁ W₁} {t : ℕ}
    (hG : IsNI G t) (hRf : IsSNI Rf t) :
    IsNI ((G.comp ((Gadget.wiring Unit n V).par Rf)).mapInputs fun _ => ()) t
```

The theorem needs SNI for `Rf` only, and it gives NI. It does not need that `Rf` keeps the secret.
The correctness of the composed gadget is a separate statement, and it needs `Implements` for `Rf`.
Lemma 4 of the thesis of Belaïd has two SNI gadgets and gives SNI (research note 03, label V). The cslib-frontier development formalizes this wiring (research note 01, label V).

`domAnd_fanOut` proves that `domAnd` is SNI at order one and loses probing
security at order one when both inputs receive the same sharing.
It then fails NI by `IsNI.isProbingSecure` and `boolEncoding_isPrivate`.
The witness is the wire of the product of `a₀` and `b₁`. After the fan-out it is `x₀ ∧ x₁`, and it needs two shares of one input.

**PINI.** The standard sequential rule allows any finite number of middle sharings.

```lean
theorem IsPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h₂ : IsPINI G₂ t) (h₁ : IsPINI G₁ t) :
    IsPINI (G₂.comp G₁) t

theorem IsPINI.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ n n V R₁ W₁} {t : ℕ}
    (h : IsPINI G t) (f : ι → ι') : IsPINI (G.mapInputs f) t
```

`IsPINI.comapOutputs` gives the same result for a selection of the outputs.
`IsNI.par`, `IsSNI.par`, and `IsPINI.par` are the theorems for parallel composition.
Cassiers and Standaert 2020, Proposition 3, treats composite gadgets of PINI gadgets (research note 03, label V).
`Network.isPINI` handles finite networks with fan-out.

**Example.** The theorems apply to the gadgets of the library directly.
For each `n` and `k` with `1 ≤ n`, the conversion `bczB2A` after the multiplication `iswMul` is SNI for the order `n - 1` (checked in scratch).
With `n = 3` and `k = 2`, the composition is probing secure for the order 2 (checked in scratch). This step needs one more fact, the privacy of the encoding: `xorEncoding_isPrivate 2 2`. Appendix A has the two proofs.

The network rules in Section 9 use semantic composition. They do not produce a flat program.

## 6. The gadgets

Each circuit in this table except `domAnd` is a function of the word size `k`, and of `n` where `n` is not fixed.
`domAnd` works on bits. It has no parameter.
The gate count (`size`) does not include the random values. A word gate has the cost one.

| Circuit | File | `n` | Gates | Random values | Security |
| --- | --- | --- | --- | --- | --- |
| `xorGadget n k` | `Linear.lean` | each | `n` | 0 | NI and PINI for each `t` |
| `addGadget n k` | `Linear.lean` | each | `n` | 0 | NI and PINI for each `t` |
| `refreshMasks n k` | `Linear.lean` | each | `2 * (n - 1)` | `n - 1` | NI and PINI for each `t` |
| `fullRefresh n k` | `Linear.lean` | each | `n * (n - 1)` | `n * (n - 1) / 2` | SNI for `n - 1` |
| `iswMul n k` | `Mult.lean` | each | `3 * n * n - 2 * n` | `n * (n - 1) / 2` | SNI for `n - 1` |
| `domAnd` | `Mult.lean` | 2 | 8 | 1 bit | SNI and probing security for 1 |
| `goubinB2A k` | `Goubin.lean` | 2 | 7 | 1 | Probing security for 1 |
| `goubinA2B k` | `Goubin.lean` | 2 | `10 + 5 * (k - 1)` with natural subtraction | 1 | Probing security for 1 |
| `goubinSNI k` | `Goubin.lean` | 2 | 9 | 2 | SNI for 1 |
| `bczB2A n k` | `HighOrderB2A.lean` | each | `bczGates n + 1` | `bczRand n` | SNI for `n - 1`, with `1 ≤ n` |

For `n ≤ 1` the order `n - 1` is zero. Then the SNI statement is trivial, because `isSNI_zero` holds for each gadget.
For `1 ≤ n` and `1 ≤ k`, the order `n - 1` is the largest possible SNI order for `fullRefresh`, `iswMul` and `bczB2A`. Appendix A applies `IsSNI.lt_of_implements`.
The reason is general. The `n` output shares of a correct gadget determine the output secret.

Section 14.2 gives source locations, instances and boundaries for the base gadget results.

### 6.1 Share-wise gadgets

`xorGadget` computes `x_j ⊕ y_j` for each index `j`. `addGadget` computes `x_j + y_j`.

```lean
-- Masking/Gadgets/Linear.lean
theorem xorGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (xorGadgetBody n k) = true
theorem xorGadget_size (n k : ℕ) : (xorGadget n k).size = n
theorem xorGadget_implements (n k : ℕ) :
    Implements ((xorGadget n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 ^^^ s 1)
theorem xorGadget_isNI (n k t : ℕ) : IsNI ((xorGadget n k).toGadget (wordInterp k)) t
theorem xorGadget_isPINI (n k t : ℕ) : IsPINI ((xorGadget n k).toGadget (wordInterp k)) t
```

The theorems for the share-wise addition use the additive encoding:

```lean
-- Masking/Gadgets/Linear.lean
theorem addGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (addGadgetBody n k) = true
theorem addGadget_size (n k : ℕ) : (addGadget n k).size = n
theorem addGadget_implements (n k : ℕ) :
    Implements ((addGadget n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (addEncoding n (BitVec k)) (fun s _ => s 0 + s 1)
theorem addGadget_isNI (n k t : ℕ) : IsNI ((addGadget n k).toGadget (wordInterp k)) t
theorem addGadget_isPINI (n k t : ℕ) : IsPINI ((addGadget n k).toGadget (wordInterp k)) t
```

### 6.2 RefreshMasks

The circuit uses `n - 1` random values. Each share but the last gets a new random value by XOR.
The last share collects all random values, one at a time.

```lean
-- Masking/Gadgets/Linear.lean
theorem refreshMasks_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n - 1) (refreshMasksBody n k) = true
theorem refreshMasks_size (n k : ℕ) : (refreshMasks n k).size = 2 * (n - 1)
theorem refreshMasks_implements (n k : ℕ) :
    Implements ((refreshMasks n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)
theorem refreshMasks_isNI (n k t : ℕ) :
    IsNI ((refreshMasks n k).toGadget (wordInterp k)) t
theorem refreshMasks_isPINI (n k t : ℕ) :
    IsPINI ((refreshMasks n k).toGadget (wordInterp k)) t
theorem refreshMasks_outputs_simulatable (n k : ℕ) (O : Finset (Fin 1 × Fin n))
    (hO : O.card ≤ n - 1) :
    Simulatable
      (((refreshMasks n k).toGadget (wordInterp k)).obs
        (((refreshMasks n k).toGadget (wordInterp k)).outWires O))
      (fun _ => ∅)
```

The last theorem says that at most `n - 1` output shares alone need no input share.
An internal probe can break this property. For three shares and `1 ≤ k`, the first update of the last share together with output share 0 refutes SNI for the order two (Section 7).

### 6.3 The full refresh

For each pair `i < j`, the circuit adds one new random value to share `i` and to share `j`.
This gadget is also known as the ISW refresh.

```lean
-- Masking/Gadgets/Linear.lean
theorem fullRefresh_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k) = true
theorem fullRefresh_size (n k : ℕ) : (fullRefresh n k).size = n * (n - 1)
theorem fullRefresh_implements (n k : ℕ) :
    Implements ((fullRefresh n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)
theorem fullRefresh_isSNI (n k : ℕ) :
    IsSNI ((fullRefresh n k).toGadget (wordInterp k)) (n - 1)
```

### 6.4 The ISW multiplication

The circuit computes the bitwise AND of two Boolean sharings.
For each pair `i < j`, it uses a new random value `r` and makes two entries of a table:

- The entry `(i, j)` is `r`.
- The entry `(j, i)` is `((r ⊕ (a_i ∧ b_j)) ⊕ (a_j ∧ b_i))`. The parentheses are important for security.

Then output share `i` is the XOR of `a_i ∧ b_i` and of all entries of row `i`.

```lean
-- Masking/Gadgets/Mult.lean
theorem iswMul_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (iswMulBody n k) = true
theorem iswMul_size (n k : ℕ) : (iswMul n k).size + 2 * n = 3 * n * n
theorem iswMul_xorNonlinearCount (n k : ℕ) : (iswMul n k).xorNonlinearCount = n * n
theorem iswMul_implements (n k : ℕ) :
    Implements ((iswMul n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 &&& s 1)
theorem iswMul_isSNI (n k : ℕ) : IsSNI ((iswMul n k).toGadget (wordInterp k)) (n - 1)
```

### 6.5 The AND gadget with domain-oriented masking

The gadget `domAnd` works on bits with two shares and one random bit `z`.

```lean
-- Masking/Gadgets/Mult.lean
def domAndBody : BuildM boolSignature (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← Bit.and a₀ b₀
  let p₀₁ ← Bit.and a₀ b₁
  let p₁₀ ← Bit.and a₁ b₀
  let p₁₁ ← Bit.and a₁ b₁
  let q₀₁ ← Bit.xor p₀₁ z
  let q₁₀ ← Bit.xor p₁₀ z
  let c₀ ← Bit.xor p₀₀ q₀₁
  let c₁ ← Bit.xor p₁₁ q₁₀
  pure [[c₀, c₁]]

theorem domAnd_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 domAndBody = true
theorem domAnd_size : domAnd.size = 8
theorem domAnd_andCount : domAnd.andCount = 4
theorem domAnd_implements :
    Implements (domAnd.toGadget boolInterp) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1)
theorem domAnd_isSNI : IsSNI (domAnd.toGadget boolInterp) 1
theorem domAnd_isProbingSecure : IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) 1
```

These theorems concern standard probes. Section 9 compares this combinational program
with versions that contain explicit registers under extended probes.

### 6.6 Goubin: Boolean to arithmetic

The conversion uses the function `Φ`:

```lean
-- Masking/Gadgets/Goubin.lean
def goubinPhi (x r : BitVec k) : BitVec k := (x ^^^ r) - r

theorem goubinPhi_isXorAffine (x : BitVec k) : IsXorAffine (goubinPhi x)
theorem goubinPhi_xor (x r s : BitVec k) :
    goubinPhi x (r ^^^ s) = x ^^^ goubinPhi x r ^^^ goubinPhi x s
```

For each fixed `x`, the function is affine over `GF(2)` in the mask `r`.
Thus the circuit can compute `Φ x r` from two evaluations with the masks `γ` and `γ ⊕ r`.
The first argument is different. For each `k ≥ 3`, some `r` makes `x ↦ goubinPhi x r` nonaffine. The proof uses `r = -1`.
For `r = 0`, `goubinPhi_zero_right` reduces the function to the identity.
Its affinity follows from `isXorLinear_id` and `IsXorLinear.isXorAffine`.

```lean
theorem not_isXorAffine_goubinPhi_left (hk : 3 ≤ k) :
    ¬ ∀ r : BitVec k, IsXorAffine (fun x => goubinPhi x r)
```

The circuit has 7 gates (5 XOR and 2 subtractions) and one random word:

```lean
-- Masking/Gadgets/Goubin.lean
def goubinB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x' := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.xor x' γ
  let t ← Word.sub t γ
  let t ← Word.xor t x'
  let g ← Word.xor γ r
  let a ← Word.xor x' g
  let a ← Word.sub a g
  let a ← Word.xor a t
  pure [[a, r]]

theorem goubinB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2ABody k) = true
theorem goubinB2A_size (k : ℕ) : (goubinB2A k).size = 7
theorem goubinB2A_xorNonlinearCount (k : ℕ) : (goubinB2A k).xorNonlinearCount = 2
theorem goubinB2A_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinB2A k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1]
theorem goubinB2A_implements (k : ℕ) :
    Implements ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s)
theorem goubinB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1
```

### 6.7 Goubin: arithmetic to Boolean

The circuit computes `(A + r) ⊕ r` with a carry recursion.
It has 9 initial gates, 5 gates for each of `k - 1` loop steps, and one final XOR gate.

```lean
-- Masking/Gadgets/Goubin.lean
def goubinA2BLoopM (a r ω : WireId) :
    ℕ → WireId → BuildM (wordSignature k) (1 * 2 + 1) WireId
  | 0, t => pure t
  | i + 1, t => do
      let g ← Word.and t r
      let g ← Word.xor g ω
      let t ← Word.and t a
      let g ← Word.xor g t
      let t ← Word.shl g 1
      goubinA2BLoopM a r ω i t

def goubinA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.shl γ 1
  let x ← Word.xor γ r
  let ω ← Word.and γ x
  let x ← Word.xor t a
  let g ← Word.xor γ x
  let g ← Word.and g r
  let ω ← Word.xor ω g
  let g ← Word.and t a
  let ω ← Word.xor ω g
  let t ← goubinA2BLoopM a r ω (k - 1) t
  let x ← Word.xor x t
  pure [[x, r]]

theorem goubinA2B_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BBody k) = true
theorem goubinA2B_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).size = 5 * k + 5
theorem goubinA2B_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinA2B k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1]
theorem goubinA2B_implements (k : ℕ) :
    Implements ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s)
theorem goubinA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1
```

`goubinA2B_not_isNI` proves failure of NI at order one for every `k ≥ 2`.
For `k = 0` the circuit has ten gates. The displayed linear formula needs `1 ≤ k`.

### 6.8 The SNI variant

The circuit `goubinSNI` has these steps. The source calls it the variant of Coron.

1. Refresh the two shares with a random word `s`: `a₁ = x₁ ⊕ s` and `a₂ = x₂ ⊕ s`.
2. With a second random word `r`, compute `Φ a₁ (r ⊕ a₂)`. Combine it with `a₁` by XOR.
3. Combine this result with `Φ a₁ r` by XOR. The result is the first output share. The second output share is `a₂`.

The sequence of the gates is important, because each intermediate wire is a possible probe.

```lean
-- Masking/Gadgets/Goubin.lean
def goubinSNIBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 2) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let s ← freshRand (randId 1 2 0)
  let a₁ ← Word.xor x₁ s
  let a₂ ← Word.xor x₂ s
  let r ← freshRand (randId 1 2 0)
  let w ← Word.xor r a₂
  let p ← Word.psi a₁ w
  let u ← Word.xor a₁ p
  let q ← Word.psi a₁ r
  let A₁ ← Word.xor u q
  pure [[A₁, a₂]]

theorem goubinSNI_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 2 (goubinSNIBody k) = true
theorem goubinSNI_size (k : ℕ) : (goubinSNI k).size = 9
theorem goubinSNI_implements (k : ℕ) :
    Implements ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s)
theorem goubinSNI_isSNI (k : ℕ) : IsSNI ((goubinSNI k).toGadget (wordInterp k)) 1
```

### 6.9 The high-order conversion of Bettale, Coron, and Zeitoun

The recursive algorithm `C n` has `n + 1` Boolean input shares and `n` arithmetic output shares.
In the library it is the builder program `bczCM`. For `n ≥ 2` it has these steps:

1. Refresh the `n + 1` shares with `n` random words. The first share collects the random words. The result is `y₁, …, y_{n+1}`.
2. Compute `z_i = Φ y₁ y_{i+1}` for `1 ≤ i ≤ n`. If `n` is even, add `y₁` to `z₁` by XOR.
3. Compute `A = C (n - 1) (y₂, …, y_{n+1})` and `B = C (n - 1) (z₁, …, z_n)`.
4. The output is `A_i + B_i` for `i ≤ n - 2`, then `A_{n-1}`, then `B_{n-1}`.

For `n = 1`, the result is `x₁ ⊕ x₂`.
The circuit `bczB2A n k` runs `C n (x₁, …, x_n, 0)`. The value 0 comes from one constant gate.

```lean
-- Masking/Gadgets/HighOrderB2A.lean
theorem bczB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (bczRand n) (bczB2ABody n k) = true
theorem bczB2A_size (n k : ℕ) : (bczB2A n k).size = bczGates n + 1
theorem bczB2A_randCount (n k : ℕ) : (bczB2A n k).randCount = bczRand n
theorem bczB2A_implements (n k : ℕ) (hn : 1 ≤ n) :
    Implements ((bczB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s)
theorem bczB2A_isSNI (n k : ℕ) (hn : 1 ≤ n) :
    IsSNI ((bczB2A n k).toGadget (wordInterp k)) (n - 1)
```

With `IsSNI.isProbingSecure` and `xorEncoding_isPrivate`, the last theorem gives probing security for the order `n - 1`.

**Agreement with the papers.** The circuits follow the descriptions in the doc comments of the library.
The primary papers were not opened for this report. Thus this report does not confirm that each circuit is equal to the published algorithm gate by gate.

## 7. Negative results

```lean
-- Masking/Gadgets/Linear.lean
theorem xorGadget_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((xorGadget n k).toGadget (wordInterp k)) 1
theorem refreshMasks_three_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((refreshMasks 3 k).toGadget (wordInterp k)) 2
-- Masking/Gadgets/Goubin.lean
theorem goubinB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinB2A k).toGadget (wordInterp k)) 1
-- Masking/Gadgets/Mult.lean
theorem domAnd_not_isPINI : ¬ IsPINI (domAnd.toGadget boolInterp) 1
theorem iswMul_not_isPINI (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsPINI ((iswMul n k).toGadget (wordInterp k)) 1
```

| Theorem | Probe set of the proof | Reason |
| --- | --- | --- |
| `xorGadget_not_isSNI` | Output share 0 | It is `x₀ ⊕ y₀`. SNI permits no input share for an output probe. |
| `refreshMasks_three_not_isSNI` | The first intermediate value of the last share, and output share 0 | The two wires use the same mask. Their XOR is a function of two input shares, but only one share is permitted. |
| `goubinB2A_not_isNI` | Output share 0 | It is `(x' ⊕ r) - r`. It does not depend on `γ`, and it needs the two input shares. |
| `domAnd_not_isPINI`, `iswMul_not_isPINI` | The product of `a₀` and `b₁` | It needs the share indices 0 and 1, but PINI permits one index for one probe. |

A negative result about NI is not an attack.
For `2 ≤ k`, the B2A conversion of Goubin is probing secure and not NI for the order one. A composition that needs NI cannot use it directly.

The public theorem about `RefreshMasks` is for three shares.
The proof in `Linear.lean` uses an internal lemma for `n + 2` shares at order two and `1 ≤ k`.
The order is important: `refreshMasks 2 1` is SNI for the order one (evaluated).

The hypotheses about `k` are necessary in these cases:

- At width zero every gadget over words is SNI at every order by the test theorem `MaskingTest.Review.X1.zero_width_sni`.
- At widths zero and one both Goubin conversions are NI at every order by `goubinB2A_isPINI_iff_order`, `goubinA2B_isPINI_iff_order` and `IsPINI.isNI`.

For comparison: the thesis of Pauls (2023) has a proof on paper that the B2A conversion of Goubin is probing secure and not NI (research note 01, label V).
The DeepMind formalization of arXiv 2303.00580 proves in Lean 4 that the masked XOR is PINI for each order, and that the DOM multiplication with two domains is not PINI (research note 01, label V). The results `xorGadget_isPINI` and `domAnd_not_isPINI` agree with it.
FreeHold proves that its DOM AND gadget is SNI and PINI for each order, in a gate-level model with registers and glitches (research note 01, label V for file headers and theorem statements). That gadget has other wires and other observations. This report did not examine the reason for the different result about PINI.

## 8. Proof ideas

### 8.1 The common pattern

To prove that an observation is simulatable, take two inputs `x` and `x'` that agree on `S`.
Then find a permutation of the random values that changes a run on `x` into a run on `x'` with the same probed values.
`sameDist_of_equiv` changes this permutation into an equality of distributions.
`SameDist.exists_equiv` gives the opposite direction for two functions on one finite domain. Thus a proof can take a permutation from a hypothesis.

### 8.2 NI gives probing security

File: `Masking/Security/Relations.lean`. The main lemma is `Simulatable.joint_sharing`.
The proof uses three hypotheses.

- `Simulatable obs S` gives a simulator from the selected shares.
- `enc.IsPrivate t` gives privacy at order `t`.
- `∀ i, (S i).card ≤ t` bounds the number of selected shares of each input by `t`.

The third hypothesis is necessary, because the lemma also gives the selected shares to the adversary. If `S i` has all shares, they determine the secret.

1. Replace the observation with a simulator that gets the shares in `S` only.
2. `IsPrivate` says that the shares in `S i` have the same distribution for each secret, for each input `i`. This step uses the bound on `S i`.
3. `sameDist_pi` combines the inputs, because their sharings are independent.
4. `SameDist.bind` adds the randomness of the simulator.

In the proof of `IsNI.isProbingSecure`, NI gives `(S i).card ≤ P.card`, and the probe set has `P.card ≤ t`. Thus the bound holds.

### 8.3 Composition

File: `Masking/Security/Composition.lean`. The main lemma for sequential composition is `Simulatable.comp_obs`.

1. Simulate `G₂` first. This gives a set `T` of middle shares.
2. Add the wires of the middle shares in `T` to the probes on `G₁`. Simulate `G₁` with the larger set.
3. Take a permutation of the first random source. For each value of the first source, take a permutation of the second source. Combine them with `Equiv.prodShear`.

The sequential theorems differ in the count of probes:

- `IsNI.comp` and `IsSNI.comp_isNI` count the middle shares as probes on `G₁`. With one middle sharing, the total is at most the number of probes on the composition.
- `IsSNI.comp` is `IsSNI.comp_isNI` with `IsSNI.isNI` for the first gadget. It does not use a better count.
- `IsNI.comp_isSNI_tight` counts the middle shares as output probes of the SNI gadget `G₁`. Thus they do not increase the number of input shares. The bound is `P₁.card` for each input.
- For PINI, the sets of share indices are the same for all middle sharings. Thus the number of middle sharings is not important.

Two theorems have a different structure:

- Parallel composition (`Simulatable.par_obs`) takes one permutation for each component and combines them with `Equiv.prodCongr`.
- `IsNI.comp_refresh` has two middle sharings. The direct one goes through `Gadget.wiring`, which is NI. The second one goes through `Rf`, where the middle shares are output probes. Thus the probes on `G` count one time only.

### 8.4 The affine property of `Φ`

Files: `Masking/Foundations/Borrow.lean`, `Masking/Gadgets/Goubin.lean`.

1. A bit of a difference is the XOR of the two bits and of the borrow (`getLsbD_sub_eq_borrow`).
2. For `(x ⊕ r) - r`, the next borrow is `r_i` if `x_i = 1`, and it is the current borrow if `x_i = 0` (`borrow_xor_self_succ`).
3. Thus each borrow bit is an affine function of `r`. The proof is an induction on the bit index (`borrow_xor_self_affine`).
4. A function is affine if each output bit is affine (`isXorAffine_iff_bits`).

### 8.5 Security of the B2A conversion of Goubin

File: `Masking/Gadgets/Goubin.lean`.

The proof tabulates the three inputs and seven gates. For a fixed secret
`s`, a uniform sharing and a fresh random word correspond bijectively to
a uniform pair `(r, γ)`. Each wire has the same law for all secrets.
Some wires use only the masks. Other wires contain a uniform mask that
hides the secret. In particular, the first output is `(x' ⊕ r) - r = s - r`.
The proof applies `isProbingSecure_one_of_wire` to these laws.

### 8.6 Correctness and security of the A2B conversion of Goubin

File: `Masking/Gadgets/Goubin.lean`.

**Correctness.** `goubinU A r i` is the carry recursion of `A + r` after `i` steps.
`add_eq_xor_goubinU` proves `A + r = A ⊕ r ⊕ goubinU A r m` for `k ≤ m + 1`.
The circuit does not compute this recursion directly. Its loop value is the carry word with a mask: `goubinU A r i ⊕ (γ <<< 1)`.
`goubinA2BLoop_eq` proves this loop invariant with bitwise identities.

**Security.** The loop has a length that depends on `k`. Thus a fixed table of wires is not sufficient.

1. The proof checks the distributions of the three inputs and nine initial gates.
2. Induction on the loop handles the five new wires in each round.
3. Some wires have the form `γ ⊕ f (γ <<< 1)` for a bitwise function. Given the lower bits of `γ`, bit `i` of the wire determines bit `i` of `γ`. This permutation preserves uniformity.
4. The final XOR combines `(γ <<< 1) ⊕ A` with the loop result. The two masks cancel.
5. For a fixed secret `s = A + r`, the last wire is `s ⊕ r`. Its distribution is uniform.

### 8.7 Security of the SNI variant

File: `Masking/Gadgets/Goubin.lean`. The proof uses `isSNI_one_of_wire`.

After the initial refresh, the two shares are a uniform sharing.
The wire laws from Section 8.5 now give simulations without input shares.
Thus each of the 9 gate wires needs no input share. This includes the output wires.
A probe on an input share needs one share.

### 8.8 Share-wise gadgets and RefreshMasks

File: `Masking/Gadgets/Linear.lean`.

- Each wire needs at most one share index. This gives PINI at every order, and `IsPINI.isNI` gives NI.
- For `refreshMasks`, the loop invariant records the size, random values and share index of each wire. The proof uses `BuildM.foldlM_inv`.
- For `refreshMasks_outputs_simulatable`, a bijection between the masks and the sharings of the fixed secret gives a uniform output sharing. The theorem then uses `xorEncoding_isPrivate`.

### 8.9 The full refresh

File: `Masking/Gadgets/Linear.lean`, namespace `FullRefresh`.

1. The loop visits each pair of distinct positions once. Applying the same mask to both shares preserves their XOR.
2. Let `p` be the number of internal probes and `o` the number of output probes, with `p + o ≤ n - 1`. Each internal probe blocks one position, and each output probe blocks one position. Thus one position is free.
3. The two inputs may differ outside the requested positions. The proof changes masks on pairs that touch the free position.
4. Each other position keeps its difference until it meets the free position. The changed mask then cancels that difference.
5. Induction over the loop proves that all observations agree. Counting the positions requested by internal probes gives the SNI budget.

### 8.10 The ISW multiplication

File: `Masking/Gadgets/Mult.lean`, namespace `ISW`.

**Correctness.** `ISW.run_pairs` proves the property `ISW.PairSpec` for each pair `i < j`:

```lean
-- Masking/Gadgets/Mult.lean
def PairSpec (s : Word.State k (2 * n + r)) (table : Table) (i j : Fin n) : Prop :=
  ∃ a b, table.lookup (i.val, j.val) = some a ∧ table.lookup (j.val, i.val) = some b ∧
    a < 2 * n + r + s.size ∧ b < 2 * n + r + s.size ∧
    ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k),
      valAt s (inputs x ρ) a ^^^ valAt s (inputs x ρ) b =
        (x 0 i &&& x 1 j) ^^^ (x 0 j &&& x 1 i)
```

This property fixes the XOR of the two entries of a pair. It does not fix the value of each entry. This is sufficient for correctness.
`ISW.run_rows` gives the rows: each output is the XOR of the entries of one row.
`ISW.xorSum_matrix` is the algebraic core: the sum of a matrix with diagonal entries `a_i ∧ b_i` and with pair sums `(a_i ∧ b_j) ⊕ (a_j ∧ b_i)` is the product of the two secrets.

**Security.**

1. Each wire gets a tag (`ISW.Tag`): `row i`, `product i j`, or `masked i j mode`. The mode is `raw` for the random value, `partialSum` for the first XOR, or `full` for the second XOR. `ISW.trace_body` and `ISW.wire_tags` prove that each wire has a tag.
2. `ISW.demand` gives one share index of each input for each tag. Thus the simulation set of each input has at most as many elements as the set of tags.
3. `ISW.baseline_safe` gives a change of the masks that keeps all internal probes.
4. The output probes can still be different. `ISW.coupling` removes these differences. It has two hypotheses: `P.card + O.card < n`, and the two inputs agree on the demanded shares `P.image (demand P u)` for each input `u`. By the first hypothesis, a free row exists. The proof uses the masks between the free row and the observed output rows.
5. `ISW.sni_of_tags` combines these steps for a gadget with `0 < n` and an allocation `f` of the masks. The tags alone are not sufficient. The theorem has two hypotheses:
   - Each wire has a tag such that the condition `ISW.Safe` gives the same value of the wire on the two inputs.
   - The difference of each output share is `xorSum (entryDiff x y q i)`.
6. `ISW.trace_body` gives the allocation, the coverage that `ISW.wire_tags` needs for the first hypothesis, and the equation of the second hypothesis.

### 8.11 The AND gadget with domain-oriented masking

File: `Masking/Gadgets/Mult.lean`. The proof uses `isSNI_one_of_wire` and examines each wire.
Each product uses one share of each input. Each wire after the XOR with `z` is uniform.
Probing security follows from `IsSNI.isProbingSecure` and `boolEncoding_isPrivate`.

### 8.12 The high-order conversion: correctness

File: `Masking/Gadgets/HighOrderB2A.lean`. `BCZ.run_cm` is an induction on `n`.
It describes a call of `bczCM base n xs` in a builder state `s`, and it has three hypotheses:

- `Valid s xs`: each input identifier refers to a wire.
- `xs.length = n + 1`.
- `base + s.nextRand + bczRand n ≤ N`: the random inputs that the call allocates exist. Here `N` is the number of circuit inputs.

Then the call adds `bczGates n` gates, consumes `bczRand n` random inputs, and returns `n` valid identifiers. For `1 ≤ n`, the sum of the outputs is the XOR of the inputs. The proof of the sum has these steps:

1. The refresh keeps the XOR of the shares (`BCZ.run_refreshFirst`).
2. `goubinPhi_foldr_xor` gives `Φ y₁` of a XOR of a list as the XOR of the values `Φ y₁ y_i`. For a list with an even length, one more term `y₁` is necessary. This is the reason for the correction of `z₁`.
3. Let `u` be the XOR of `y₂, …, y_{n+1}`. The first child gives shares with the sum `u`. The second child gives shares with the sum `Φ y₁ u = (y₁ ⊕ u) - u`.
4. The total sum is `y₁ ⊕ u`, which is the secret.

### 8.13 The high-order conversion: security

Files: `Masking/Gadgets/BCZSimulation.lean`, `Masking/Gadgets/HighOrderB2A.lean`.

The SNI statement alone is not strong enough for the induction.
The two children `C (n - 1)` have `n - 1` outputs, and the merge step can use more probes than the SNI order of a child permits.
The proof uses a stronger statement with two types of request:

```lean
-- Masking/Gadgets/BCZSimulation.lean
abbrev Request (n : ℕ) := Option (Finset (Fin n))

def Budget (n p o : ℕ) {m : ℕ} : Request m → Prop
  | none => p + o = n
  | some S => S.card ≤ if p + o < n then p else n
```

Here `p` is the number of internal probes and `o` is the number of output probes.

- `some S`: the simulator gets the input shares in `S`. Below the budget it gets at most `p` shares. At equality it can get up to `n` of the `n + 1` shares.
- `none`: the simulator gets the XOR of all input shares. This is permitted only for `p + o = n`.

`BCZ.simulate` is the result for one call of `bczCM`. It has these hypotheses:

- `1 ≤ n`, and the hypotheses of `BCZ.run_cm` about the inputs and the random inputs.
- The states `s` and `t` and the list `ds` are the states before and after the call and its result.
- Each internal probe is in `BCZ.Region`: it is a gate that the call added or a random input that the call allocated. Thus an input share is not an internal probe of the call.
- Each output probe is one of the returned identifiers `ds`.
- The number of probes is at most `n`.

The induction follows the recursive calls.

1. Divide the internal probes into four sets: the local steps (refresh and `Φ`), the first child, the second child, and the merge step.
2. `BCZ.MergeTrace.select` moves the output probes and the merge probes to outputs of the two children. A probe on a sum needs one output of each child.
3. `BCZ.select_local` classifies each local probe. A probe on a refresh mask or on an intermediate value of the first share is a function of input share 1 and of all masks but one. Each other local probe is a function of `y₁` and of one more value `y_i`.
4. The two children give two requests by the induction hypothesis.
5. `BCZ.couple` finds one request for the parent. Then, for each pair of inputs that match this request, it gives a permutation of the `n` refresh masks. The permutation satisfies the local probes and the two child requests. The theorem needs `2 ≤ n` and `p + o ≤ n`, and these bounds:
   - `L.card + T.card + a + b + m ≤ p`. Here `L` and `T` are the two types of local probes, `a` and `b` are the internal probes of the children, and `m` is the number of merge probes.
   - `u ≤ o + m`, `v ≤ o + m`, and `u + v ≤ o + m + (n - 2)`. Here `u` and `v` are the output probes of the children.
   - The request of the first child is in its budget if `a + u ≤ n - 1`. The same holds for the second child with `b + v ≤ n - 1`.
6. `BCZ.simulation_step` combines this permutation with the permutations of the two children. Its hypotheses are the bounds of step 5, the layout of the masks (first the `n` refresh masks, then the masks of the two children), the equations for the input wires of the children, and `hmatch`: equal values for the local probes and for the child probes give equal values for all probes of the parent. The result is `BCZ.SimulationAux`, which has no bound on the number of probes. The proof has two cases:
   - If `p + o > n`, the parent requests all input shares, and the two inputs are equal.
   - If `p + o ≤ n`, the proof uses `BCZ.couple`. For `p + o = n`, the request can be the XOR of all input shares. For `p + o < n`, the request has at most `p` shares.
7. `SimulationAux.simulate` gives `BCZ.simulate` for `p + o ≤ n`.
8. The outer circuit uses the case `p + o < n`, so the request contains at most `p` shares. A direct probe on an input lies outside the call region and costs one share. The appended constant zero is known. This proves SNI at order `n - 1`.

Research note 03 (Section 7, label V) records two statements of Bettale, Coron, and Zeitoun 2018 that are near:

- Lemma 7: the gadget `C_n` has `n + 1` input shares and `n` output shares. For fewer than `n` probes, at most `t_c` input shares are sufficient, where `t_c` is the number of internal probes. For exactly `n` probes, the XOR of all input shares is a second case. The type `BCZ.Request` has the same two cases.
- Theorem 2: the conversion is SNI for fewer than `n` probes. `bczB2A_isSNI` has the same form.

This report does not claim that the proof is the same as the proof in the paper.

### 8.14 The negative results

Each proof uses the same steps.

1. Give one probe set and assume that a set `S` of permitted size simulates it.
2. The size of `S` is too small. Thus one necessary share is not in `S`.
3. Give two inputs that agree on `S`.
4. Equality of observation counts gives a random value for the second input with the same probed values.
5. The equations between the probed values have no solution. This is a contradiction.

## 9. Costs, security bounds and constructions

### 9.1 General measures

File: `Masking/Complexity/Measures.lean`.

| Measure | Meaning | Main theorems |
| --- | --- | --- |
| `MaskedCircuit.size` | All gates including constants and unused gates. Inputs, aliases and output selections are free. | Section 6 |
| `MaskedCircuit.randCount` | Declared random values including unused ones. A uniform word supplies `k` bits. | Section 9.5 |
| `countOps` | The number of gates that satisfy a predicate | `countOps_le`, `countOps_add_countOps_not` |
| `weightedSize` | The sum of the gate costs | `weightedSize_one`, `weightedSize_indicator`, `weightedSize_mono` |
| `weightedDepth` | Maximum weighted depth over all gates, including unused ones | `weightedDepth_le_weightedSize` |
| `width` | Peak number of live wires at step boundaries in program order | `width_le`, `card_le_width`, `width_mono`, `liveCount_last` |
| `evalTimed` | Evaluation in the cost monad `TimeM` of CSLib | `evalTimed_ret`, `evalTimed_time` |

The theorem `evalTimed_time` proves that the time in the cost monad is `weightedSize`.

Three points about these measures:

- `xorNonlinearCount`, `addNonlinearCount`, and `andCount` count operation names with the flags of Section 2.2. They do not examine the function that a gate computes.
- In `width`, each circuit input is available from step 0. Random values are circuit inputs. Thus a random value that a gate uses late counts as live from the start.
- `oneWordB2A_depth` proves depth four with unit gate costs. The Boolean AND count is a count in the given program. Taking a minimum requires specifying a class of implementations.

### 9.2 Asymptotic cost and recurrences

`Masking/Complexity/Asymptotics.lean` has two groups of definitions.
`IsBigOAtTop`, `IsThetaAtTop`, and `IsPolyBounded` use the asymptotic notions of Mathlib. `isBigOAtTop_iff` gives an equivalent statement with natural numbers.
`KIndependent` and `KLinear` are direct conditions on natural numbers: `cost n k = cost n k'` for all `n`, `k`, `k'`, and, for each `n`, a bound `a * k + b` for all `k`.
`not_isPolyBounded_two_pow` proves that `2 ^ n` has no polynomial bound.

`Masking/Complexity/Recurrence.lean` solves the recurrences that recursive gadgets have, for example `doubling_rec_unroll` and `doubling_rec_linear_from`.

### 9.3 The cost of the high-order conversion

File: `Masking/Gadgets/HighOrderB2A.lean`. The file defines four cost functions that its doc comments attribute to papers, and one exact count.

| Function | Recurrence | Closed form (proved) |
| --- | --- | --- |
| `bczOps` | `T 1 = 1`, `T n = 2 * T (n - 1) + 6 * n + 1` | `bczOps_closed (n : ℕ) (hn : 1 ≤ n) : bczOps n + 6 * n + 13 = 10 * 2 ^ n` |
| `bczRand` | `R 1 = 0`, `R n = 2 * R (n - 1) + n` | `bczRand_closed (n : ℕ) (hn : 1 ≤ n) : bczRand n + n + 2 = 3 * 2 ^ (n - 1)` |
| `coronOps` | `T 2 = 11`, `T n = 2 * T (n - 1) + 12 * n - 3` | `coronOps_closed (n : ℕ) (hn : 2 ≤ n) : coronOps n + 12 * n + 21 = 14 * 2 ^ n` |
| `coronRand` | `R 2 = 2`, `R n = 2 * R (n - 1) + 3 * n - 2` | `coronRand_closed (n : ℕ) (hn : 2 ≤ n) : coronRand n + 3 * n + 4 = 3 * 2 ^ n` |
| `bczGates` | `G 1 = 1`, `G n = 2 * G (n - 1) + 5 * n - 2`, plus 1 if `n` is even | None. `two_pow_le_bczGates` and `bczGates_le_bczOps` are bounds. |

- The closed forms are theorems about the recurrences of the library. They do not show that a recurrence is in a paper. The next table gives the evidence for the source of each function.
- `bczGates` is the exact number of gates of the program `bczCM`. `bczB2A_size` adds one constant gate.
- `coronB2A_randCount` identifies the random count of the Coron circuit with `coronRand n`.
  By `coronB2A_size_add_coronRand`, its gate count plus `coronRand n` plus
  `coronSelect n` equals `coronOps n + 1`.

| Function | Paper in the doc comments | Evidence in research note 02 |
| --- | --- | --- |
| `bczOps` | Bettale, Coron, Zeitoun 2018 | The formula `10 * 2 ^ n - 6 * n - 13`: label S (search result only) |
| `bczRand` | Bettale, Coron, Zeitoun 2018 | The recurrence: label S. The closed form: label D (a derivation of the project). |
| `coronOps` | Coron 2017 | The formula `14 * 2 ^ n - 12 * n - 21`: label S |
| `coronRand` | Coron 2017 | Not confirmed. The note gives no formula. |

```lean
-- Masking/Gadgets/HighOrderB2A.lean
theorem bczGates_le_bczOps (n : ℕ) : bczGates n ≤ bczOps n
theorem two_pow_le_bczGates (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ bczGates n
theorem bczGates_isTheta : IsThetaAtTop bczGates fun n => 2 ^ n
theorem bczOps_le_coronOps (n : ℕ) (hn : 3 ≤ n) : bczOps n ≤ coronOps n
theorem bczRand_le_coronRand (n : ℕ) (hn : 2 ≤ n) : bczRand n ≤ coronRand n
theorem not_isPolyBounded_bczOps : ¬ IsPolyBounded bczOps
theorem bczB2A_size_kIndependent : KIndependent fun n k => (bczB2A n k).size
theorem bczB2A_randCount_kIndependent : KIndependent fun n k => (bczB2A n k).randCount
```

Thus the cost of the conversion does not depend on the word size, and it is exponential in the number of shares.
Research note 02 (V) discusses conversions by Coron, Großschädl and Vadnala (2014)
and Schneider, Paglialonga, Oder and Güneysu (2019). Section 9.8 specifies the
Lean constructions and their units. Each paper uses its own cost model.

Values for small `n` (evaluated):

| `n` | `bczGates n` | `bczB2A` gates | `bczOps n` | `coronOps n` | `bczRand n` | `coronRand n` |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 11 | 12 | 15 | 11 | 2 | 2 |
| 3 | 35 | 36 | 49 | 55 | 7 | 11 |
| 4 | 89 | 90 | 123 | 155 | 18 | 32 |
| 5 | 201 | 202 | 277 | 367 | 41 | 77 |
| 6 | 431 | 432 | 591 | 803 | 88 | 170 |
| 7 | 895 | 896 | 1225 | 1687 | 183 | 359 |
| 8 | 1829 | 1830 | 2499 | 3467 | 374 | 740 |

`bczGates_le_bczOps` bounds the inner program `bczCM`. The counts agree at
zero and one share by reduction. The circuit adds one constant gate, so
at one share it has two gates while `bczOps 1 = 1`.

Charging one operation per random word is the convention discussed in
research note 02 (S). The following kernel proofs in `MaskingTest.Review.X1`
compare the cost functions in this tree.

```lean
theorem bcz_gap_step (n : ℕ) :
    bczGates (n + 2) + bczRand (n + 2) + (if (n + 2) % 2 = 0 then 2 else 3) =
      2 * (bczGates (n + 1) + bczRand (n + 1)) + 6 * (n + 2) + 1

theorem bcz_charged_lt (n k : ℕ) (hn : 2 ≤ n) :
    (bczB2A n k).size + (bczB2A n k).randCount < bczOps n
```

The first proof unfolds the recurrences and splits on parity. Each step
costs two fewer operations than the local term of `bczOps` for even
share counts and three fewer for odd counts. Induction from two shares
gives a strict inequality even after charging for the outer constant gate.

### 9.4 Vocabulary for lower bounds

`Masking/Complexity/LowerBound.lean` defines `minCost` and the functions `probingComplexity`, `niComplexity`, and `sniComplexity`.
A value is the smallest cost of a well-formed circuit that is correct and secure. The values are in `ℕ∞`, because such a circuit possibly does not exist.
Each security minimum ranges over circuits satisfying `WellFormed`, correctness and the specified notion. The class permits incomplete layouts and repeated sources. The general function `minCost` accepts any predicate on candidates.
The theorems are general: for example `niComplexity_le_sniComplexity`, `probingComplexity_le_niComplexity`, and `sniComplexity_le`. The last one says that the cost of one well-formed and correct SNI circuit is an upper bound.
`two_pow_le_bczGates` bounds one construction. The next sections also give bounds
that quantify over competing implementations.

### 9.5 Lower bounds

#### Random words for a Boolean refresh

[A1](../directions/A1.md) uses one input and one output with XOR decoding.
The following kernel results count declared uniform words in `wordSignature k`.
The lower bound needs neither output validity nor a complete input layout.


```lean
def OutputsSimulatable (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ O : Finset (κ × Fin nO), O.card ≤ t → Simulatable (G.obs (G.outWires O)) (fun _ => ∅)

theorem MaskedCircuit.le_randCount_of_xorRefresh {n k : ℕ} (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hsni : IsSNI (c.toGadget (wordInterp k)) (n - 1))
    (himp : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)) :
    n - 1 ≤ c.randCount

theorem sniComplexity_xorRefresh_two (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 2 k) (xorEncoding 2 k)
        (fun s => s) 1 (fun c => c.randCount) = 1

theorem sniComplexity_xorRefresh_three (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 3 k) (xorEncoding 3 k)
        (fun s => s) 2 (fun c => c.randCount) = 2

theorem sniComplexity_xorRefresh_three_one (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 3 k) (xorEncoding 3 k)
        (fun s => s) 1 (fun c => c.randCount) = 1
```

With positive width, order `n - 1` costs at least `n - 1` words. The bound is exact
for two and three shares. At order one, three shares need only one word.

**Proof.** SNI with no internal probes gives `OutputsSimulatable`. For a fixed
input, the secret and any `n - 1` output values determine the missing value.
Changing the secret while preserving the other positions preserves the count.
Changing one position at a time gives equal counts on valid sharings. Thus
`(2^k)^(n-1)` divides the tape size for positive share counts. The zero-share
case has bound zero. For three shares `refreshThree` computes the XOR of two
fresh words before masking the last share. A shift of the tape preserves the
probed labels and requested outputs. The separate order-one witness
`oneRandRefresh` returns zero, the mask and the secret XOR the mask.
The first output is constant. The other two are individually uniform.
A deterministic tape cannot hide every output of a nonconstant correct
refresh at positive order.

```lean
theorem oneRandRefresh_isSNI (k : ℕ) :
    IsSNI ((oneRandRefresh k).toGadget (wordInterp k)) 1

theorem oneRandRefresh_not_isUniform (hk : 1 ≤ k) (x : Fin 1 → Fin 3 → BitVec k) :
    ¬ IsUniform (fun ρ => ({0} : Finset (Fin 3)).restrict
      (((oneRandRefresh k).toGadget (wordInterp k)).output x ρ 0))

theorem minCost_outputsSimulatable_xorRefresh (n k : ℕ) (hk : 1 ≤ k) :
    minCost (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n =>
        c.WellFormed ∧
        Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s => s) ∧
        OutputsSimulatable (c.toGadget (wordInterp k)) (n - 1))
      (fun c => c.randCount) = ((n - 1 : ℕ) : ℕ∞)
```

The one-probe proof checks every wire. A constant output needs no shares
and has zero count at value one when `k ≥ 1`. For all share counts and
positive widths, imposing only the displayed output simulation condition
on well-formed correct refreshes gives minimum `n - 1`. The same projection
count proves necessity. The program `refreshMasks` attains the bound.

#### Bit AND gates for conversion

[A2](../directions/A2.md) uses Boolean constants, NOT, XOR and binary AND.
The port pair identifies a word and a bit. Packing groups bit outputs in
little-endian order. Correctness is tested after packing. The cost counts AND
gates in the original bit program. All results below are kernel proofs.


```lean
def Gadget.packWords (G : Gadget (ι × Fin k) (κ × Fin k) nI nO Bool R W) :
    Gadget ι κ nI nO (BitVec k) R (Fin k → W) where
  wire w x r := BitVec.ofFnLE fun b => G.wire (w b) (bitShares x) r
  out q j b := G.out (q, b) j

theorem le_andCount_of_a2b_shares (e : ℕ) (hI : 2 ^ e < nI)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding nI (BitVec k))
      (xorEncoding nO k) fun x => x) : 2 ^ e * (k - 1 - e) ≤ c.andCount

theorem le_andCount_of_a2b (hI : 2 ≤ nI)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding nI (BitVec k))
      (xorEncoding nO k) fun x => x) : k - 1 ≤ c.andCount

theorem minCost_andCount_a2b (hO : 0 < nO) (k : ℕ) :
    minCost (fun c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 nO =>
      c.WellFormed ∧ Implements (c.toGadget boolInterp).packWords (addEncoding 2 (BitVec k))
        (xorEncoding nO k) fun x => x)
      (fun c => c.andCount) = (k - 1 : ℕ)

theorem minCost_andCount_maskedAdd (hI : 0 < nI) (hO : 0 < nO) (k : ℕ) :
    minCost (fun c : MaskedCircuit boolSignature (Fin 2 × Fin k) (Fin 1 × Fin k) nI nO =>
      c.WellFormed ∧ Implements (c.toGadget boolInterp).packWords (xorEncoding nI k)
        (xorEncoding nO k) fun x _ => x 0 + x 1)
      (fun c => c.andCount) = (k - 1 : ℕ)
```

Two free arithmetic shares force at least `k - 1` AND gates. More than `2^e`
shares give the displayed stronger family of bounds. For exactly two input
shares and any positive output count the minimum equals `k - 1`. The same
minimum holds for addition of two Boolean-shared words with positive share
counts. These minima impose correctness and valid outputs only.

**Proof.** Fix the tape and restrict the input bits. For positive
`j = k - 1 - e`, use `j` free low bits on each of `2^e` shares and bit `e`
on one more. The sum reaches its top bit precisely on the all-ones assignment.
That bit has degree `2^e * j + 1`. XOR decoding costs no ANDs. The degree
bound for a circuit with `c` ANDs is `c + 1`. Taking `e = 0` gives the
two-share bound. A carry circuit spends one AND per required carry and can
place the result in one output share with zeros elsewhere. At widths zero and
one the natural subtraction gives zero.


```lean
theorem one_le_andCount_of_b2a (hI : 0 < nI) (hO : nO ≤ 5) (hk : 2 ≤ k)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (xorEncoding nI k)
      (addEncoding nO (BitVec k)) fun x => x)
    (hs : IsProbingSecure (c.toGadget boolInterp) (boolEncoding nI) 1) : 1 ≤ c.andCount
```

For the reverse direction, one-probe security on **bits**, positive input share
count, at most five output shares and width at least two force an AND.
Without ANDs each wire is affine. The two low bits of the decoded sum and
the single-output-bit laws force at least six output positions by counting
the supports of bit differences. The width-two circuit `affineB2A` attains
six output shares with zero ANDs. This rules out extending the conclusion
to six outputs under the same assumptions.

```lean
theorem affineB2A_implements :
    Implements (affineB2A.toGadget boolInterp).packWords (xorEncoding 2 2)
      (addEncoding 6 (BitVec 2)) fun x => x

theorem affineB2A_andCount : affineB2A.andCount = 0

theorem affineB2A_isProbingSecure :
    IsProbingSecure (affineB2A.toGadget boolInterp) (boolEncoding 2) 1
```

The proof expands the two low bits of each output and checks their packed
sum. Each observed bit can be simulated with at most one share per input
bit. Privacy of the Boolean sharing then gives one-probe security.

#### Multiplication randomness

[A4](../directions/A4.md) uses namespace `MultRandomness`. The bound holds
for semantic gadgets with any wire type. The output law uses a finite tape
type `R`. The ring bound counts independent uniform ring elements.
The results in this subsection are kernel proofs.


```lean
def IsLooseNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S

theorem isUniform_outputs_of_isLooseNI {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F R W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsLooseNI G d) (x : Fin 2 → Fin (d + 1) → F) (s : Fin (d + 1)) :
    IsUniform (fun r (j : Fin d) => G.output x r 0 (s.succAbove j))

theorem le_randomness_of_isNI {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {m : ℕ} {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsNI G d) : d ≤ m

theorem niComplexity_bool_two :
    niComplexity (ι := Fin 2) (κ := Fin 1) boolInterp (boolEncoding 3) (boolEncoding 3)
      (fun s _ => s 0 && s 1) 2 MaskedCircuit.randCount = 2
```

Deleting any one output of a correct order-`d` loose NI multiplication leaves
a uniform tuple for each fixed input. Over a nontrivial ring, order-`d` NI
therefore requires at least `d` elements. For three Boolean shares the
order-two NI minimum is two random bits.

**Proof.** Simulate the projections omitting two different positions in turn.
Each simulation leaves a free input share on each side. Change those shares
around a rectangle and compose the tape permutations. The mixed difference
of multiplication realizes any displacement of one output coordinate.
Invariance under these shifts gives uniform counts and divisibility by the
ring cardinality to power `d`. This argument uses output wires only.
`MultRandomness.and32` supplies the matching three-share NI upper bound.
The separate field theorem `MultRandomness.proposition_5_6` assumes visible
coins and biaffine outputs and gives `(d + 1) / 2 ≤ m` with natural division.

```lean
variable {R V W : Type*} [Fintype R] [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {κ : Type*} {d nI : ℕ} {mul : V → V → V}

theorem le_randomness_of_isLooseNI [Nontrivial V] {m : ℕ}
    (G : Gadget (Fin 2) κ nI (d + 1) V (Fin m → V) W) (k : κ)
    (hd : d < nI) (hzero_mul : ∀ β, mul 0 β = 0) (hmul_zero : ∀ α, mul α 0 = 0)
    (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, G.wire (G.out k j) x r = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hni : IsLooseNI G d) : d ≤ m

theorem proposition_5_6 {d m : ℕ} {F W : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W} (hrand : RandomOnWires G)
    (_hcond : HasBiaffineOutputs G)
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsLooseNI G d) : (d + 1) / 2 ≤ m
```

The stronger bound needs a surjective operation on a nontrivial finite
additive commutative group with absorbing zero on both sides. The selected
port has `d + 1` shares and the input share count exceeds `d`. The rectangle
argument above works in this generality. For the field statement,
`RandomOnWires` means that each coin is a wire. The proof observes all
coins together with each half of the outputs in turn. A missing row and
column in each half contradict the mixed differences of the full product.
This argument does not use the biaffinity hypothesis.

```lean
theorem niComplexity_mod_one (q : ℕ) [NeZero q] [Fact (1 < q)] :
    niComplexity (ι := Fin 2) (κ := Fin 1) (modInterp q) (addEncoding 2 (ZMod q)) (addEncoding 2 (ZMod q))
      (fun s _ => s 0 * s 1) 1 MaskedCircuit.randCount = 1

theorem niComplexity_word_one {k : ℕ} (hk : 0 < k) :
    niComplexity (ι := Fin 2) (κ := Fin 1) (wordInterp k) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s _ => s 0 &&& s 1) 1 MaskedCircuit.randCount = 1

theorem niComplexity_bool_one :
    niComplexity (ι := Fin 2) (κ := Fin 1) boolInterp (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) 1 MaskedCircuit.randCount = 1
```

For two shares the order-one NI minimum is one residue for `q > 1`,
one word for bitwise AND at positive width, and one bit for Boolean AND.
The upper bounds use `MultRandomness.domMul`, `iswMul` and `domAnd`,
respectively. The lower bounds specialize the counting argument.

### 9.6 Simulation, order and fan-out

[A3](../directions/A3.md) works at the gadget level. The following results are
kernel proofs. No gate basis or cost measure enters the simulation rules.

#### Which input shares are necessary?

For `[Fintype R] [DecidableEq Ω]`, change one coordinate and compare the laws.


```lean
def DependsOnShare (obs : (ι → Fin n → V) → R → Ω) (i : ι) (j : Fin n) : Prop :=
  ∃ x x', (∀ i' j', (i', j') ≠ (i, j) → x i' j' = x' i' j') ∧ ¬ SameDist (obs x) (obs x')

noncomputable def simSupport (obs : (ι → Fin n → V) → R → Ω) (i : ι) : Finset (Fin n) :=
  Finset.univ.filter (DependsOnShare obs i)

theorem Simulatable.inter {obs : (ι → Fin n → V) → R → Ω} {S₁ S₂ : ι → Finset (Fin n)}
    (h₁ : Simulatable obs S₁) (h₂ : Simulatable obs S₂) :
    Simulatable obs fun i => S₁ i ∩ S₂ i

theorem simulatable_iff_simSupport_subset [Finite ι] {obs : (ι → Fin n → V) → R → Ω}
    {S : ι → Finset (Fin n)} : Simulatable obs S ↔ ∀ i, simSupport obs i ⊆ S i

theorem exists_not_exists_isLeast_simulatable :
    ∃ obs : (ℕ → Fin 1 → Bool) → Unit → Bool,
      ¬ ∃ S, IsLeast {S : ℕ → Finset (Fin 1) | Simulatable obs S} S
```

Any two simulation families have a simulating intersection. For finitely many input
ports, the coordinates that can change the law form the least such family.
The proof mixes two full tuples, taking the first tuple on the first family and
the second elsewhere. Each simulation supplies one equality of laws. For the
least family, change the remaining coordinates one at a time. With countably many
inputs the predicate “eventually every bit is true” ignores each individual
coordinate yet distinguishes the constant sequences. A least family would be empty.


```lean
def SimulatableOn (D : Set (ι → Fin n → V)) (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, AgreeOn S x x' → SameDist (obs x) (obs x')

def secretDomain (enc : Encoding n V) (s : ι → V) : Set (ι → Fin n → V) :=
  {x | ∀ i, enc.decode (x i) = s i}

theorem not_simulatableOn_inter (n k : ℕ) (hk : 1 ≤ k) (s : ι → BitVec k) (i : ι) :
    SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0}) ∧
      SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0}ᶜ) ∧
      ¬ SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0} ∩ {0}ᶜ)
```

On a fixed XOR fibre with at least two positive-width shares, share zero can be
recovered from itself or from the secret and the complement. Its value can vary,
so the empty intersection cannot simulate it. The mixed tuple used above may
leave the fibre.

```lean
def IsSolvable (enc : Encoding n V) : Prop :=
  ∀ (x : Fin n → V) (j : Fin n) (s : V), ∃ v, enc.decode (Function.update x j v) = s

theorem SimulatableOn.inter_of_free [Fintype R] [DecidableEq Ω] {enc : Encoding n V}
    (henc : enc.IsSolvable) {s : ι → V} {obs : (ι → Fin n → V) → R → Ω}
    {S₁ S₂ : ι → Finset (Fin n)} (h₁ : SimulatableOn (secretDomain enc s) obs S₁)
    (h₂ : SimulatableOn (secretDomain enc s) obs S₂) (hfree : ∀ i, ∃ j, j ∉ S₁ i ∧ j ∉ S₂ i) :
    SimulatableOn (secretDomain enc s) obs fun i => S₁ i ∩ S₂ i
```

The condition `Encoding.IsSolvable` permits any one coordinate to restore
a desired secret. When each input has a position outside both families,
repair the mixed tuple at that position. The two simulations still apply,
so their intersection suffices on the fixed fibre.

#### Loose NI and the full input product

`IsLooseNI` uses `[Fintype R] [DecidableEq V]`. The observability predicate
is `Gadget.InputsProbeable`. The bridge in `Security/LooseNIBridge.lean`
is definitional equality. Both loose notions allow `t` shares per input.
The equivalence with tight NI on gadgets also assumes `[DecidableEq W]`.


```lean
def IsLooseNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S

def InputsProbeable (G : Gadget ι κ nI nO V R W) : Prop :=
  ∀ (i : ι) (j : Fin nI), ∃ w, ∀ x r, G.wire w x r = x i j

theorem isLooseNI_iff_multRandomness {ι κ V R W : Type*} {nI nO : ℕ}
    [Fintype R] [DecidableEq V] (G : Gadget ι κ nI nO V R W) (t : ℕ) :
    IsLooseNI G t ↔ MultRandomness.IsLooseNI G t

theorem isLooseNI_iff_isNI [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} (ht : t < nI)
    (hG : G.InputsProbeable) : IsLooseNI G t ↔ IsNI G t

theorem MaskedCircuit.isLooseNI_iff_isNI {σ : Cslib.Circuits.Signature.{0}} [Finite ι]
    [Inhabited V] [Fintype V] [DecidableEq V] {c : MaskedCircuit σ ι κ nI nO} (h : c.Complete)
    (I : Cslib.Circuits.Interpretation σ V) {t : ℕ} (ht : t < nI) :
    IsLooseNI (c.toGadget I) t ↔ IsNI (c.toGadget I) t
```

For finite input ports, observable shares and `t < nI`, this gives the tight
allowance `P.card`. The proof adds input probes outside a purportedly oversized
least family. The enlarged observation would need more than `t` shares of
one input. A complete circuit supplies the input wires.


```lean
theorem exists_isLooseNI_not_isNI (n t k : ℕ) (ht : 2 ≤ t) (htn : t < n) (hk : 1 ≤ k) :
    ∃ J : Finset (Fin n), IsLooseNI (partialXor J k) t ∧ ¬ IsNI (partialXor J k) t

theorem isLooseNI_not_isNI_of_le (n t k : ℕ) (hn : 2 ≤ n) (htn : n ≤ t) (hk : 1 ≤ k) :
    (partialXor (Finset.univ : Finset (Fin n)) k).withInputs.InputsProbeable ∧
      IsLooseNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t ∧
      ¬ IsNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t

theorem exists_inputsProbeable_isLooseNI_not_isNI (n t : ℕ) (ht : 2 ≤ t) (htn : t < n) :
    ∃ G : Gadget ℕ Unit n 1 Bool Unit (Unit ⊕ ℕ × Fin n),
      G.InputsProbeable ∧ IsLooseNI G t ∧ ¬ IsNI G t
```

The first example exposes a partial XOR that needs two shares for one probe.
At `t ≥ n` the full XOR with visible inputs gives a second example since loose
NI permits every share. With infinitely many inputs, the eventual truth of a
conjunction can ignore the finitely many rows touched by direct probes.
The loose simulator uses the conjunction positions elsewhere. One position
per row cannot determine this eventual property.

#### Order and negative results

For these gadget rules take finite tapes and decidable equality on values and
wires. The common-share PINI rule also requires finite outputs.


```lean
theorem IsNI.of_pred {G : Gadget ι κ nI nO V R W} (h : IsNI G (nI - 1)) (t : ℕ) : IsNI G t

theorem IsPINI.of_pred [Fintype κ] {G : Gadget ι κ n n V R W} (h : IsPINI G (n - 1)) (t : ℕ) :
    IsPINI G t

theorem IsSNI.lt_of_implements [Nonempty R] {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t)
    {encIn : Encoding nI V} {encOut : Encoding nO V} {f : (ι → V) → κ → V}
    (hf : Implements G encIn encOut f) (hsurj : encIn.IsSurjective) {s s' : ι → V} {k : κ}
    (hne : f s k ≠ f s' k) : t < nO
```

NI and PINI extend from the predecessor order to all orders. When the previous
budget is exceeded, NI can request every share. PINI can request every index
outside the output request. SNI has a different boundary. With the displayed
reachability and tape hypotheses, requesting every share of a nonconstant port
without internal probes would give the same decoded value for two different results.

```lean
theorem IsProbingSecure.lt_of_inputsProbeable [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype V]
    [Nontrivial V] [Nonempty R] {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ}
    (h : IsProbingSecure G enc t) (hG : G.InputsProbeable) (hsurj : enc.IsSurjective) :
    t < nI
```

Probing security has a corresponding strict bound on the input side.
For nonempty finite input ports and tapes, two distinct values and a
surjective decoder, all the visible shares of one port reveal its secret.
An observation attained for one secret is impossible for the other.


```lean
def crossXor (n k : ℕ) :
    Gadget (Fin 2) Unit (n + 2) (n + 2) (BitVec k) Unit (Option (Fin 2 × Fin (n + 2))) where
  wire
    | none, x, _ => x 0 0 ^^^ (x 1 0 ^^^ x 1 1)
    | some p, x, _ => x p.1 p.2
  out _ j := some (0, j)

theorem crossXor_isProbingSecure_iff (n k : ℕ) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure (crossXor n k) (xorEncoding (n + 2) k) t ↔ t ≤ n + 1

theorem crossXor_not_isNI (n k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : 1 ≤ t) :
    ¬ IsNI (crossXor n k) t
```

At positive width, this gadget protects up to `n + 1` probes on `n + 2`
shares yet fails every positive NI order. A shift of unobserved inputs matches
secret experiments. All shares of one input determine its secret. For NI the
extra wire alone already needs two positions of the second sharing.


```lean
theorem iswMul_fanOut_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure (((iswMul n k).toGadget (wordInterp k)).mapInputs fun _ => ())
      (xorEncoding n k) t ↔ 2 * t < n

theorem permXor_fanOut_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure ((permXor n k Fin.revPerm).mapInputs fun _ => ()) (xorEncoding n k) t ↔
      2 * t < n

theorem domAnd_fanOut :
    IsSNI (domAnd.toGadget boolInterp) 1 ∧
      ¬ IsProbingSecure ((domAnd.toGadget boolInterp).mapInputs fun _ => ())
        (boolEncoding 2) 1
```

With the same XOR sharing on both inputs, ISW and XOR with reversal protect
exactly the orders with `2 * t < n`. For sufficiency, merge the two sets of
requested shares and use privacy. For necessity, use products or XORs of
opposite positions and, when the count is odd, the middle input wire.
The two-share Boolean DOM example uses the product of the two different positions.

### 9.7 Composition beyond two stages

#### Networks

[C1](../directions/C1.md) uses cells with finite ports, wires and tapes. Each
step retains the previous sharings, adds the new outputs and takes a product
with the new tape. The function supplying the new cell can repeat a source.
These semantic results are kernel proofs with no program cost assumption.


```lean
inductive Network (V : Type) (n : ℕ) (ι : Type) : Type → Type 1
  /-- The network without cells. Its sharings are the network inputs. -/
  | nil : Network V n ι ι
  /-- Append the cell `C` to the network `N`. Input `a` of `C` is the sharing `f a` of `N`. -/
  | snoc {κ : Type} (N : Network V n ι κ) (C : Cell V n) (f : C.In → κ) :
      Network V n ι (κ ⊕ C.Out)

def toGadget : {κ : Type} → (N : Network V n ι κ) → Gadget ι κ n n V N.Rand N.Wire
  | _, .nil => Gadget.wiring ι n V
  | _, .snoc N C f => N.toGadget.append C.gadget f

def select (N : Network V n ι κ) (g : μ → κ) : Gadget ι μ n n V N.Rand N.Wire :=
  N.toGadget.comapOutputs g

theorem implements (N : Network V n ι κ) (enc : Encoding n V) (φ : N.Functions)
    (h : N.CellsImplement (fun _ => enc) φ) : Implements N.toGadget enc enc (N.eval φ)

theorem isPINI [hκ : Fintype κ] (N : Network V n ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) : IsPINI N.toGadget t

theorem isPINI_select [Fintype κ] [Fintype μ] (N : Network V n ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) (g : μ → κ) : IsPINI (N.select g) t
```

The last two definitions and the theorems are in `Network`. The PINI section
uses decidable equality on `V` and `ι`. Cell correctness gives correctness of
network evaluation. PINI cells give PINI on every sharing, hence also on any
finite selection. Induction starts with wiring. Appending a cell passes its
common index request to the previous network, retaining earlier requested
outputs. A repeated connection costs no additional indices.


```lean
def paths [DecidableEq ι] (strong : Cell V n → Bool) :
    {κ : Type} → (N : Network V n ι κ) → N.Vertex → κ → ℕ
  | _, .nil => fun (i k : ι) => if i = k then 1 else 0
  | _, .snoc N C f => fun u k =>
    match u, k with
    | .inl u, .inl k => N.paths strong u k
    | .inl u, .inr _ => if strong C then 0 else ∑ a, N.paths strong u (f a)
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => 1

def SinglePath [DecidableEq ι] (strong : Cell V n → Bool) :
    {κ : Type} → Network V n ι κ → Prop
  | _, .nil => True
  | _, .snoc N _ f => N.SinglePath strong ∧ ∀ u, ∑ a, N.paths strong u (f a) ≤ 1

def SingleUse (N : Network V n ι κ) (t : ℕ) : Prop :=
  ∀ e e' : N.Edge, N.source e = N.source e' → ¬ (N.target e).IsRefresh t →
    ¬ (N.target e').IsRefresh t → e = e'

theorem isNI_of_singlePath [DecidableEq ι] (N : Network V n ι κ) {t : ℕ}
    (strong : Cell V n → Bool) (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hS : ∀ C ∈ N.cells, strong C = true → C.IsSNI t) (hN : N.SinglePath strong) :
    IsNI N.toGadget t

theorem isSNI_of_singlePath [DecidableEq ι] (N : Network V n ι κ) {t : ℕ}
    (strong : Cell V n → Bool) (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hS : ∀ C ∈ N.cells, strong C = true → C.IsSNI t) (hN : N.SinglePath strong)
    (g : μ → κ) (hg : ∀ m, ∃ C, N.producer (g m) = some C ∧ C.IsSNI t) :
    IsSNI (N.select g) t

theorem isNI [DecidableEq ι] (N : Network V n ι κ) {t : ℕ} (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (hN : N.SingleUse t) : IsNI N.toGadget t

theorem isSNI [DecidableEq ι] (N : Network V n ι κ) {t : ℕ} (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (hN : N.SingleUse t) (g : μ → κ)
    (hg : ∀ m, ∃ C, N.producer (g m) = some C ∧ C.IsSNI t) : IsSNI (N.select g) t
```

With decidable equality on values, `Network.SinglePath` allows at most one
path from each earlier vertex into each new cell without passing through a
marked cell. All cells must be NI and marked ones SNI. For SNI, every selected
sharing also needs an SNI producer. The proof propagates requests backwards.
An unmarked cell forwards costs along its paths. A marked cell can handle
output requests without charging them to the inputs. The path sum prevents
double charging the same source.

`Network.SingleUse` permits at most one use of each sharing outside refresh
cells. A refresh here is SNI with at most one input. To obtain the path condition
this way, every cell must have at most one output.


```lean
theorem swapXor_cells_isNI (t : ℕ) : ∀ C ∈ swapXor.cells, C.IsNI t

theorem swapXor_singleUse (t : ℕ) : swapXor.SingleUse t

theorem swapXor_not_isNI : ¬ IsNI swapXor.toGadget 1

theorem squareIsw_not_isNI (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsNI (squareIsw n k).toGadget 1
```

The two outputs of a cell can reconverge at an XOR and expose both positions
with one probe. This proves the need for the output restriction in the
single-use rule. Feeding a single sharing to both inputs of an ISW cell
also violates order-one NI for the displayed range.

```lean
variable {κ : Type} {V : Type} {n : ℕ} {R₁ R₂ W₁ W₂ : Type}
variable [Fintype κ] [Fintype R₁] [Fintype R₂] [Fintype W₁] [Fintype W₂]
variable [DecidableEq κ] [DecidableEq W₁] [DecidableEq W₂]

def refreshMul (Rf : Gadget (Fin 1) (Fin 1) n n V R₁ W₁) (M : Gadget (Fin 2) κ n n V R₂ W₂) :
    Network V n (Fin 2) ((Fin 2 ⊕ Fin 1) ⊕ κ) :=
  (Network.nil.snoc ⟨Fin 1, Fin 1, R₁, W₁, Rf⟩ fun _ => 0).snoc ⟨Fin 2, κ, R₂, W₂, M⟩
    fun a => if a = 0 then .inr 0 else .inl 1

theorem IsSNI.isPINI {ι κ : Type*} {n : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V]
    [DecidableEq W] [Subsingleton ι] [Fintype κ] [Subsingleton κ] {G : Gadget ι κ n n V R W}
    {t : ℕ} (h : IsSNI G t) : IsPINI G t

theorem IsSNI.refresh_mul_isPINI [DecidableEq V] [Subsingleton κ]
    {Rf : Gadget (Fin 1) (Fin 1) n n V R₁ W₁}
    {M : Gadget (Fin 2) κ n n V R₂ W₂} {t : ℕ} (hR : IsSNI Rf t) (hM : IsSNI M t) :
    IsPINI ((refreshMul Rf M).select (Sum.inr : κ → _)) t
```

For at most one input and output the SNI request is already a common
index set of the permitted size. For the two-input rule, refresh the
first input and select only the second cell's outputs. Both cells must
be SNI, and the second has at most one output port. The first request of
the second cell becomes an output request on the refresh. The other request,
the refresh's internal cost and direct input probes fit a shared PINI
budget. Neither statement requires a particular arithmetic operation.

#### Different share counts

[B4](../directions/B4.md) labels positions by a type `D`. An output request
is a set of labels shared by all output ports. The standard finite tape and
decidable equality assumptions apply. The label type has decidable equality,
and the output port type is finite.


```lean
def sharesIn [DecidableEq D] (d : Fin n → D) (A : Finset D) : Finset (Fin n) :=
  Finset.univ.filter fun j => d j ∈ A

def IsPINIOn (G : Gadget ι κ nI nO V R W) (dI : Fin nI → D) (dO : Fin nO → D) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset D), P.card + A.card ≤ t →
    ∃ B : Finset D, B.card ≤ P.card ∧
      Simulatable (G.obs (P ∪ G.outWiresAt (sharesIn dO A))) (fun _ => sharesIn dI (A ∪ B))

theorem IsPINIOn.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {dI : Fin nI → D} {dM : Fin nM → D} {dO : Fin nO → D}
    {t : ℕ} (h₂ : IsPINIOn G₂ dM dO t) (h₁ : IsPINIOn G₁ dI dM t) :
    IsPINIOn (G₂.comp G₁) dI dO t

theorem IsPINIOn.isNI {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D} {dO : Fin nO → D} {t : ℕ}
    (h : IsPINIOn G dI dO t) (hd : Function.Injective dI) : IsNI G t

theorem isSNI_iff_isPINIOn_disjoint [Unique ι] [Subsingleton κ] {G : Gadget ι κ nI nO V R W}
    {t : ℕ} : IsSNI G t ↔ IsPINIOn G (Sum.inl : Fin nI → Fin nI ⊕ Fin nO) Sum.inr t
```

`IsPINIOn.comp` needs identical intermediate labels and independent tapes.
It applies the second simulation, passes its extra labels and the output
request to the first, then takes the union of both extra sets. Injective input
labels bound positions by labels and give NI. With one input and at most one
output, distinct sum injections represent SNI exactly. The injections keep
input requests separate from output requests.

```lean
theorem isPINIOn_iff_isPINI {G : Gadget ι κ n n V R W} {d : Fin n → D}
    (hd : Function.Injective d) {t : ℕ} : IsPINIOn G d d t ↔ IsPINI G t
```

With the same injective labelling at both ends, mapping requested positions
to labels preserves cardinality. Pulling back the extra labels cannot
increase it. This recovers ordinary PINI in both directions.


```lean
theorem bczCore_isPINIOn_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (dI : Fin (n + 1) → D)
    (dO : Fin n → D) (t : ℕ) :
    IsPINIOn ((bczCore n k).toGadget (wordInterp k)) dI dO t ↔
      t < (Finset.univ.image dO).card ∨ ∀ i, dI i ∈ Finset.univ.image dO
```

The BCZ core converts `n + 1` Boolean shares to `n` arithmetic shares.
At positive width and positive `n`, labelled PINI holds exactly below the
number of output labels or when the output labels cover every input label.
SNI handles the small requests. Requesting all output labels with no internal
probe forces the decoded answer and hence every input position.

```lean
def SimulatableDec [Fintype R] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (enc : Encoding n V) (S : ι → Finset (Fin n)) : Prop :=
  ∀ x x', AgreeOn S x x' → (∀ i, enc.decode (x i) = enc.decode (x' i)) →
    SameDist (obs x) (obs x')

theorem bczCore_full_order (n k : ℕ) (hn : 1 ≤ n)
    (P : Finset (Option (Wire (bczCore n k).inputCount (bczCore n k).size)))
    (O : Finset (Fin 1 × Fin n)) (h : P.card + O.card = n) :
    let G := (bczCore n k).toGadget (wordInterp k)
    (∃ S : Finset (Fin (n + 1)), S.card ≤ n ∧
        Simulatable (G.obs (P ∪ G.outWires O)) fun _ => S) ∨
      SimulatableDec (G.obs (P ∪ G.outWires O)) (xorEncoding (n + 1) k) fun _ => ∅

theorem bczCore_outputs_not_simulatable (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (S : Finset (Fin (n + 1))) (hS : S.card ≤ n) :
    let G := (bczCore n k).toGadget (wordInterp k)
    ¬ Simulatable (G.obs (G.outWires Finset.univ)) fun _ => S
```

At exactly `n` requests the core proof allows either at most `n` of the
`n + 1` shares or just the decoded input. The two cases follow from the
recursive simulation in Section 8.13. For all outputs at positive width,
fix any `n` input positions. Completing them to two different secrets
changes the decoded result. Thus the decoded-input case is essential.

**Two-share word circuits.** These kernel statements separate the base
conversions from two one-word constructions.


```lean
theorem goubinA2B_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinA2B k).toGadget (wordInterp k)) 1

theorem goubinB2A_isPINI_iff_order (k t : ℕ) :
    IsPINI ((goubinB2A k).toGadget (wordInterp k)) t ↔ t = 0 ∨ k ≤ 1

theorem goubinA2B_isPINI_iff_order (k t : ℕ) :
    IsPINI ((goubinA2B k).toGadget (wordInterp k)) t ↔ t = 0 ∨ k ≤ 1

theorem goubinB2AOneRand_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinB2AOneRand k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 ^^^ x 0 1) - (x 0 1 ^^^ γ 0), x 0 1 ^^^ γ 0]

theorem goubinA2BOneRand_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinA2BOneRand k).toGadget (wordInterp k)).output x γ 0 =
      ![γ 0 ^^^ ((x 0 0 + x 0 1) ^^^ x 0 1), γ 0 ^^^ x 0 1]

theorem goubinB2AOneRand_isSNI (k : ℕ) :
    IsSNI ((goubinB2AOneRand k).toGadget (wordInterp k)) 1

theorem goubinA2BOneRand_isSNI (k : ℕ) :
    IsSNI ((goubinA2BOneRand k).toGadget (wordInterp k)) 1

theorem goubinB2AOneRand_isPINI (k t : ℕ) :
    IsPINI ((goubinB2AOneRand k).toGadget (wordInterp k)) t

theorem goubinA2BOneRand_isPINI (k t : ℕ) :
    IsPINI ((goubinA2BOneRand k).toGadget (wordInterp k)) t
```

Each base conversion is PINI precisely at order zero or width at most one.
At larger widths the first output depends on both inputs. The variants
randomize the second share and adjust the first to preserve the secret. In
A2B the last XOR uses the masked intermediate and the carry loop result.
The wire proofs simulate each internal probe from at most one share. Each
output alone is uniform by a permutation of the coin. This gives order-one
SNI and then PINI at every order. B2A uses seven word gates and A2B uses
`5 * k + 5` at positive width. Each declares one fresh word.

```lean
theorem goubinB2AOneRand_size (k : ℕ) : (goubinB2AOneRand k).size = 7

theorem goubinA2BOneRand_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2BOneRand k).size = 5 * k + 5

theorem one_le_randCount_of_isPINI_b2a (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 1 ≤ c.randCount

theorem one_le_randCount_of_isPINI_a2b (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 1 ≤ c.randCount
```

The sizes follow from the fixed B2A body and the A2B loop invariant.
For widths at least two each conversion needs a fresh word under
order-one PINI. Without randomness the tape type is a singleton.
An output request for one index forces the corresponding output to
depend on that input index alone. Evaluating the decoding identity
on the four pairs of zero and one contradicts this dependence in
both directions. The bounds count declared words in the given basis.

```lean
theorem goubinSNI_isPINI (k t : ℕ) : IsPINI ((goubinSNI k).toGadget (wordInterp k)) t

theorem bczB2A_isPINI (n k : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    IsPINI ((bczB2A n k).toGadget (wordInterp k)) t

theorem comp_goubinA2B_not_isPINI [Fintype R₂] [Nonempty R₂] [DecidableEq W₂] (k t : ℕ)
    (hk : 2 ≤ k) (ht : 1 ≤ t) (G₂ : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R₂ W₂) :
    ¬ IsPINI (G₂.comp ((goubinA2B k).toGadget (wordInterp k))) t

theorem comp_goubinB2A_not_isPINI [Fintype R₂] [Nonempty R₂] [DecidableEq W₂] (k t : ℕ)
    (hk : 2 ≤ k) (ht : 1 ≤ t) (G₂ : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R₂ W₂) :
    ¬ IsPINI (G₂.comp ((goubinB2A k).toGadget (wordInterp k))) t
```

The refreshed Goubin conversion and the positive-share BCZ circuit are
PINI at every order by the one-port SNI implication and order extension.
For the two base conversions at width at least two, appending any indicated
gadget with a nonempty tape leaves the original wires observable. PINI
at a positive order would imply NI at order one on these wires, contradicting
the output dependence proved above.

### 9.8 Further conversion circuits

#### Coron and the CGV adders

[C2a](../directions/C2a.md) gives kernel proofs for word programs. The two
conversions use the same number of shares at both interfaces.


```lean
def coronB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (coronRand n) (coronB2ABody n k)

theorem coronB2A_implements (n k : ℕ) :
    Implements ((coronB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s)

theorem coronB2A_isSNI (n k : ℕ) :
    IsSNI ((coronB2A n k).toGadget (wordInterp k)) (n - 1)

theorem coronB2A_size_add_coronRand (n k : ℕ) :
    (coronB2A n k).size + coronRand n + coronSelect n = coronOps n + 1
```

Coron's conversion preserves the secret and satisfies SNI at order `n - 1`
for all share counts and widths. For zero or one share the order is zero.
The recursive proof tracks the sum of the returned shares. It treats the
two-share call separately, simulates refresh and compression in each branch,
then couples the two recursive calls at the merge. The gate count includes
one outer constant. The displayed identity relates it to the operation count.


```lean
def secAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (secAddRand n k) (secAddBody n k)

def cgvA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (cgvA2BRand n k) (cgvA2BBody n k)

theorem secAdd_isNI (n k : ℕ) : IsNI ((secAdd n k).toGadget (wordInterp k)) (n - 1)

theorem secAddRipple_isNI (n k : ℕ) :
    IsNI ((secAddRipple n k).toGadget (wordInterp k)) (n - 1)

theorem secAdd_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((secAdd n k).toGadget (wordInterp k)) 1

theorem secAddRipple_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((secAddRipple n k).toGadget (wordInterp k)) 1

theorem cgvA2B_implements (n k : ℕ) :
    Implements ((cgvA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s)

theorem cgvA2B_isSNI (n k : ℕ) : IsSNI ((cgvA2B n k).toGadget (wordInterp k)) (n - 1)

theorem cgvA2B_size (n k : ℕ) : (cgvA2B n k).size = cgvA2BGates n k + 1

theorem cgvA2BGates_eq (n k : ℕ) (hk : 1 ≤ k) :
    cgvA2BGates n k = (n - 1) * (2 * n + 3 * n ^ 2 * k)

theorem cgvA2BRand_eq (n k : ℕ) (hk : 1 ≤ k) :
    cgvA2BRand n k = (n - 1) * (n + k * (n * (n - 1) / 2))
```

Both adders satisfy order-`n - 1` NI. Both fail order-one SNI for positive
width and share count. Bit zero of each output is the XOR of the corresponding
input bits. An output-only request allows no input shares, so changing one
of these bits refutes SNI.

The conversion uses `secAdd`, the word carry recurrence, to accumulate
fresh Boolean sharings of each arithmetic share. `secAddRipple` is the
separate bit-by-bit carry implementation. The proof works backwards through
the additions. It propagates indices through linear operations and uses
ISW simulation for each product. Below the share count, a resharing needs
its source only when probed internally. This recovers SNI for the conversion.
The gate count is cubic in `n` at fixed positive width, including the extra
constant as shown. `cgvA2BRand` counts declared words. For `n > 0`,
`coronB2A_isUniform_output` and `cgvA2B_isUniform_output` give uniform valid
outputs even with fixed input shares.

```lean
theorem coronB2A_randCount (n k : ℕ) : (coronB2A n k).randCount = coronRand n

theorem secAdd_implements (n k : ℕ) :
    Implements ((secAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1)

theorem secAddRipple_implements (n k : ℕ) :
    Implements ((secAddRipple n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1)

theorem cgvA2B_randCount (n k : ℕ) : (cgvA2B n k).randCount = cgvA2BRand n k

theorem coronB2A_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (coronB2A n k).randCount → BitVec k =>
      (⟨((coronB2A n k).toGadget (wordInterp k)).output x ρ 0, coronB2A_implements n k x ρ 0⟩ :
        (addEncoding n (BitVec k)).Sharing (xorSum (x 0)))

theorem cgvA2B_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (cgvA2B n k).randCount → BitVec k =>
      (⟨((cgvA2B n k).toGadget (wordInterp k)).output x ρ 0, cgvA2B_implements n k x ρ 0⟩ :
        (xorEncoding n k).Sharing (∑ j, x 0 j))
```

The random counts follow from the builder parameters. Correctness of both
adders follows by decoding their successive carries. For the output laws the
proofs apply SNI, cancellation of the output encoding and surjectivity of
the input decoder. Positive share count supplies a sharing of each secret.

#### Prefix and table A2B

[C2b](../directions/C2b.md) uses two shares. The leakage model here reads whole
words. The prefix circuit is the Lean reconstruction. Equivalence to a particular
published instruction sequence is not proved. All results below are kernel proofs.


```lean
def ksRounds (k : ℕ) : ℕ := max (Nat.clog 2 (k - 1)) 1

theorem ksA2B_implements (k : ℕ) :
    Implements ((ksA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s)

theorem ksA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((ksA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1

theorem ksA2B_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((ksA2B k).toGadget (wordInterp k)) 1

theorem ksA2B_size (k : ℕ) : (ksA2B k).size = 28 * ksRounds k - 3

theorem ksA2B_andGateCount (k : ℕ) :
    (ksA2B k).countOps (fun op => decide (op = WordOp.and)) = 8 * ksRounds k - 2

theorem ksA2B_randCount (k : ℕ) : (ksA2B k).randCount = 3
```

The prefix recurrence doubles the span of its carry information each round.
The proof tracks each wire through the blocks. Successive XOR changes of
the three random words are triangular permutations for fixed inputs.
This gives equal single-wire laws across uniformly shared secrets at every
width. The first output is `(A + r) XOR r`. At width at least two it
depends on both shares, so NI fails. The AND count here is a **word** count.

```lean
theorem ksA2B_size_lt_goubinA2B_size (k : ℕ) (hk : 27 ≤ k) :
    (ksA2B k).size < (goubinA2B k).size
```

At widths at least 27 the prefix circuit uses fewer gates than Goubin's
A2B. Substitution of the two sizes reduces the comparison to an inequality
between the round count and a power of two, proved by induction.


```lean
def tableInterp (K c : ℕ) : Interpretation (tableSignature K c) (BitVec K)
  | .word op, x => wordInterp K op x
  | .lookup, x =>
      x ⟨(x ⟨0, Nat.succ_pos _⟩).toNat % 2 ^ c + 1,
        Nat.succ_lt_succ (Nat.mod_lt _ (Nat.two_pow_pos c))⟩

def ctA2B (c n : ℕ) : MaskedCircuit (tableSignature (c * n) c) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (ctA2BBody c n)

def debraizeA2B (c n : ℕ) : MaskedCircuit (tableSignature (c * n) (c + 1)) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 2 (debraizeA2BBody c n)

theorem ctA2B_implements (c n : ℕ) :
    Implements ((ctA2B c n).toGadget (tableInterp (c * n) c)) (addEncoding 2 (BitVec (c * n)))
      (xorEncoding 2 (c * n)) (fun s => s)

theorem ctA2B_isProbingSecure (c n : ℕ) :
    IsProbingSecure ((ctA2B c n).toGadget (tableInterp (c * n) c))
      (addEncoding 2 (BitVec (c * n))) 1

theorem ctA2B_not_isNI (c n : ℕ) (h : 2 ≤ c * n) :
    ¬ IsNI ((ctA2B c n).toGadget (tableInterp (c * n) c)) 1

theorem debraizeA2B_implements (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    Implements ((debraizeA2B c n).toGadget (tableInterp (c * n) (c + 1)))
      (addEncoding 2 (BitVec (c * n))) (xorEncoding 2 (c * n)) (fun s => s)

theorem debraizeA2B_not_isProbingSecure (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    ¬ IsProbingSecure ((debraizeA2B c n).toGadget (tableInterp (c * n) (c + 1)))
      (addEncoding 2 (BitVec (c * n))) 1
```

Here `c` is the chunk width and `n` counts chunks. A lookup takes an address
and all entries as arguments and returns one entry. Table construction,
addresses, individual cells and results are probeable. The cost charges one
gate per lookup. The model omits memory timing and internal selection logic.

For Coron and Tchulkine the chunk invariant reconstructs the masked sum.
A permutation of the arithmetic mask and fresh word proves each wire safe.
Correctness and probing security include zero widths. The same output
dependence as in the prefix circuit excludes NI at total width at least two.
For Debraize, positive chunks and at least two of them suffice for correctness
and for failure of one-probe security. The second address before including
the carry can be zero for secret zero and cannot be zero for secret `2^c`.
The proof uses this difference of supports.


```lean
theorem ctA2B_size (c n : ℕ) (hn : 1 ≤ n) : (ctA2B c n).size = 3 * 2 ^ c + 19 * n + 5

theorem ctA2B_lookupCount (c n : ℕ) : (ctA2B c n).countOps (fun op => op.isLookup) = n

theorem debraizeA2B_size (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (debraizeA2B c n).size = 6 * 2 ^ (c + 1) + 17 * n + 9

theorem debraizeA2B_lookupCount (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (debraizeA2B c n).countOps (fun op => op.isLookup) = n
```

Counting table-generation gates and loop steps gives these sizes. Each
circuit uses one lookup per chunk in the indicated range. The first declares
one random word, the second two.

#### B2A modulo a positive integer

[C2c](../directions/C2c.md) gives kernel proofs over `modSignature q`.
A bit port accepts ring elements. On Boolean values embedded as zero and one,
`ringXor` computes XOR. There is no primality assumption.


```lean
def ringXor (a b : V) : V := a + b - 2 * (a * b)

def bitEncoding (n : ℕ) (V : Type*) [CommRing V] : Encoding n V where
  decode x := (List.ofFn x).foldr ringXor 0

theorem modRefresh_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((modRefresh n q).toGadget (modInterp q)) (n - 1)

theorem modMul_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((modMul n q).toGadget (modInterp q)) (n - 1)

theorem modAdd_isPINI (n q t : ℕ) [NeZero q] :
    IsPINI ((modAdd n q).toGadget (modInterp q)) t

theorem modAdd_not_isSNI (n q t : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 2 ≤ q) (ht : 1 ≤ t) :
    ¬ IsSNI ((modAdd n q).toGadget (modInterp q)) t

theorem b2aBit_isNI (n q t : ℕ) [NeZero q] :
    IsNI ((b2aBit n q).toGadget (modInterp q)) t

theorem secB2ABit_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((secB2ABit n q).toGadget (modInterp q)) (n - 1)
```

For nonzero modulus, refresh and multiplication are SNI at order `n - 1`.
A masked matrix assigns one input index per probe and shifts the masks on
unobserved positions. Circuit wire equations transfer the semantic simulation.
Share-wise addition is PINI at every order. A single requested output
changes with its input, excluding positive-order SNI for `n ≥ 1, q ≥ 2`.
The one-bit converter has NI at all orders. The induction separates probes
that read the sum of the new masks from those whose masks can be shifted.
A final independent refresh gives SNI for the refreshed version.


```lean
def secB2A (n k q : ℕ) : MaskedCircuit (modSignature q) (Fin k) (Fin 1) n n :=
  MaskedCircuit.build k n n 1 (k * (n * (n - 1))) (secB2ABody n q k)

def IsTotalSNI [Fintype ι] [Fintype R] [DecidableEq V] [DecidableEq W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∑ i, (S i).card) ≤ P.card ∧ Simulatable (G.obs (P ∪ G.outWires O)) S

theorem secB2A_implements (n k q : ℕ) (hk : 1 ≤ k) :
    Implements ((secB2A n k q).toGadget (modInterp q)) (bitEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s _ => ∑ u : Fin k, 2 ^ (u : ℕ) * s u)

theorem secB2A_isTotalSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsTotalSNI ((secB2A n k q).toGadget (modInterp q)) (n - 1)

theorem secB2A_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI ((secB2A n k q).toGadget (modInterp q)) (n - 1)

theorem secB2A_size (n k q : ℕ) (hk : 1 ≤ k) :
    (secB2A n k q).size + 2 * n = k * (ModQ.bitGates n + 2 * n)

theorem secB2A_randCount (n k q : ℕ) : (secB2A n k q).randCount = k * (n * (n - 1))
```

For positive width the decoded value is the weighted sum of the bit secrets.
The correctness statement also permits `q = 0`. Security needs a finite
residue type. Independent refreshed bit conversions followed by share-wise
doubling and addition give a bound on the **sum** of the numbers of input
shares requested across bit columns. Ordinary SNI follows. The count uses
modular gates and uniform residues. There are `k` copies of the bit circuit
and `2 * n` more gates for each subsequent column.


```lean
def secB2AWord (n k q : ℕ) : Gadget (Fin 1) (Fin 1) n n (BitVec k ⊕ ZMod q)
    (Fin (secB2A n k q).randCount → ZMod q)
    (ExtractWire n k ⊕ Option (Wire (secB2A n k q).inputCount (secB2A n k q).size)) where
  wire
    | .inl w, x, _ => .inl (w.value fun j => toWord (x 0 j))
    | .inr w, x, r => .inr (((secB2A n k q).toGadget (modInterp q)).wire w
        (fun u j => (((ExtractWire.bit u j).value fun j => toWord (x 0 j)).toNat : ZMod q)) r)
  out i j := .inr (((secB2A n k q).toGadget (modInterp q)).out i j)

theorem secB2AWord_correct (n k q : ℕ) (hk : 1 ≤ k) (x : Fin n → BitVec k)
    (r : Fin (secB2A n k q).randCount → ZMod q) :
    ∑ j, toResidue ((secB2AWord n k q).output (fun _ j => .inl (x j)) r 0 j) =
      (((xorEncoding n k).decode x).toNat : ZMod q)

theorem secB2AWord_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI (secB2AWord n k q) (n - 1)
```

The word interface is a gadget with tagged word and residue values. On word
inputs it returns an additive sharing of the unsigned XOR result reduced
modulo `q`. Each extraction wire uses one input index. Union these indices
with all positions requested for the bit circuit. Total SNI bounds this union
by the internal probe count. The gate formulas above cover the modular circuit.
For `n + 1` shares, `k ≥ 1` and `q ≠ 0`, `secB2A_probing_bits` and
`secB2AWord_probing` compare laws for at most `n` probes under independent
uniform Boolean bit sharings and uniform XOR word sharings respectively.

```lean
theorem secB2A_probing_bits (n k q : ℕ) [NeZero q] (hk : 1 ≤ k)
    (P : Finset (Option (Wire (secB2A (n + 1) k q).inputCount (secB2A (n + 1) k q).size)))
    (hP : P.card ≤ n) (s s' : Fin k → Bool) :
    SameDist
      (fun p : ((u : Fin k) → (boolEncoding (n + 1)).Sharing (s u)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        ((secB2A (n + 1) k q).toGadget (modInterp q)).obs P
          (fun u j => ringBit ((p.1 u).1 j)) p.2)
      (fun p : ((u : Fin k) → (boolEncoding (n + 1)).Sharing (s' u)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        ((secB2A (n + 1) k q).toGadget (modInterp q)).obs P
          (fun u j => ringBit ((p.1 u).1 j)) p.2)

theorem secB2AWord_probing (n k q : ℕ) [NeZero q] (hk : 1 ≤ k)
    (P : Finset (ExtractWire (n + 1) k ⊕
      Option (Wire (secB2A (n + 1) k q).inputCount (secB2A (n + 1) k q).size)))
    (hP : P.card ≤ n) (s s' : Fin 1 → BitVec k) :
    SameDist
      (fun p : ((i : Fin 1) → (xorEncoding (n + 1) k).Sharing (s i)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        (secB2AWord (n + 1) k q).obs P (fun i j => .inl ((p.1 i).1 j)) p.2)
      (fun p : ((i : Fin 1) → (xorEncoding (n + 1) k).Sharing (s' i)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        (secB2AWord (n + 1) k q).obs P (fun i j => .inl ((p.1 i).1 j)) p.2)
```

Both proofs turn SNI into NI and apply privacy to the selected positions
of the original encoding. Mapping bits to residues or injecting words into
the sum type preserves those distribution equalities.

### 9.9 Extended probes and registers

[C3](../directions/C3.md) replaces each probe by an observation of a finite
set of wires. All four notions charge the original request. They extend the
output requests too. The statements in this section are kernel proofs.


```lean
variable [Fintype R] [DecidableEq V] [DecidableEq W]

def IsRobustProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (ext : W → Finset W) (enc : Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).1) p.2)

/-- Robust `t`-non-interference for the extension map `ext`. -/
def IsRobustNI (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P.biUnion ext)) S

/-- Robust `t`-strong non-interference for the extension map `ext`. -/
def IsRobustSNI (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs ((P ∪ G.outWires O).biUnion ext)) S

/-- Robust `t`-probe-isolating non-interference for the extension map `ext`. -/
def IsRobustPINI [Fintype κ] (G : Gadget ι κ n n V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ B : Finset (Fin n),
      B.card ≤ P.card ∧
        Simulatable (G.obs ((P ∪ G.outWiresAt A).biUnion ext)) (fun _ => A ∪ B)
```

Singleton extensions recover the four standard notions. For the implication
back to ordinary probes the extended values must determine the original
wire. The following predicates are in `Gadget`. Determination need not mean
literal membership.


```lean
def Determines (G : Gadget ι κ nI nO V R W) (Q P : Finset W) : Prop :=
  ∀ x x' r r', (∀ w ∈ Q, G.wire w x r = G.wire w x' r') →
    ∀ w ∈ P, G.wire w x r = G.wire w x' r'

def IsExtension (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) : Prop :=
  ∀ w, G.Determines (ext w) {w}

def glitchExt (c : RegisterCircuit σ ι κ nI nO) :
    Option (Wire c.inputCount c.size) → Finset (Option (Wire c.inputCount c.size))
  | none => {none}
  | some w => (glitchWire c.program c.isReg w).image some

def transitionExt (prev : W → Option W) (w : W) : Finset W := insert w (prev w).toFinset

def transitionGlitchExt (prev : W → Option W) (ext : W → Finset W) (w : W) : Finset W :=
  (transitionExt prev w).biUnion ext
```

`RegisterCircuit.glitchExt` follows combinational arguments recursively up to
circuit inputs and register outputs. Induction on the program recovers each
gate value from these stable signals. A transition includes the current
wire and its supplied predecessor, when present. The combined map extends
both. The transition definitions alone give no sequential device guarantee.

```lean
theorem isExtension_glitchExt [Inhabited V] (c : RegisterCircuit σ ι κ nI nO)
    (I : Interpretation σ V) : (c.toGadget I).IsExtension c.glitchExt

theorem IsRobustPINI.transitionExt [Fintype κ] {G : Gadget ι κ n n V R W}
    {prev : W → Option W} {ext : W → Finset W} {t : ℕ}
    (h : IsRobustPINI G (transitionGlitchExt prev ext) t) (hext : G.IsExtension ext) :
    IsRobustPINI G (transitionExt prev) t
```

The first result belongs to `RegisterCircuit`. For the second, a determining
extension recovers the wire values for both elements of a transition.
Consequently robust PINI for combined observations implies robust PINI for
the transitions alone, with the same order and predecessor map.

#### Composition

For independent finite tapes and decidable equality on values and wires,
the input map records which second-stage wires are connected to the first.


```lean
def Gadget.IsInputMap (G : Gadget ι κ nI nO V R W) (src : W → Option (ι × Fin nI)) : Prop :=
  ∀ w i j, src w = some (i, j) → ∀ x r, G.wire w x r = x i j

def compExt (G₁ : Gadget ι κ nI nM V R₁ W₁) (ext₁ : W₁ → Finset W₁) (ext₂ : W₂ → Finset W₂)
    (src : W₂ → Option (κ × Fin nM)) : W₁ ⊕ W₂ → Finset (W₁ ⊕ W₂)
  | .inl w => (ext₁ w).image .inl
  | .inr w => (ext₂ w).biUnion fun v =>
      match src v with
      | none => {.inr v}
      | some p => (ext₁ (G₁.out p.1 p.2)).image .inl

theorem IsRobustPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {src : W₂ → Option (κ × Fin n)} {t : ℕ}
    (h₂ : IsRobustPINI G₂ ext₂ t) (h₁ : IsRobustPINI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) :
    IsRobustPINI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t

theorem IsRobustNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)} {t : ℕ}
    (h₂ : IsRobustNI G₂ ext₂ t) (h₁ : IsRobustNI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) : IsRobustNI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t

theorem IsRobustSNI.comp_isRobustNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)} {t : ℕ}
    (h₂ : IsRobustSNI G₂ ext₂ t) (h₁ : IsRobustNI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) : IsRobustSNI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t
```

Robust PINI composes with any finite middle family. Robust NI followed by
robust NI or SNI preserves the respective conclusion through one middle
sharing. The proof simulates the second stage first and substitutes the
first-stage cones at marked inputs. Determination recovers the middle values
needed by that simulation. A correct mark describes the wire value.
Only marked wires propagate the extension. `RegisterCircuit.inputSrc`
marks all share inputs.

#### Boolean AND circuits


```lean
def hpc2Shares (n : ℕ) : RegisterCircuit (regSignature boolSignature) (Fin 2) (Fin 1) n n :=
  (MaskedCircuit.build 2 n n 1 (n * (n - 1) / 2) (HPC2.body n)).withRegs

theorem hpc2Shares_implements (n : ℕ) :
    Implements ((hpc2Shares n).toGadget (regInterp boolInterp)) (boolEncoding n) (boolEncoding n)
      (fun s _ => s 0 && s 1)

theorem hpc2Shares_isRobustPINI (n t : ℕ) :
    IsRobustPINI ((hpc2Shares n).toGadget (regInterp boolInterp)) (hpc2Shares n).glitchExt t

theorem hpc2Shares_isRobustProbingSecure (n : ℕ) :
    IsRobustProbingSecure ((hpc2Shares (n + 1)).toGadget (regInterp boolInterp))
      (hpc2Shares (n + 1)).glitchExt (boolEncoding (n + 1)) n

theorem hpc2Shares_size (n : ℕ) : (hpc2Shares n).size = n * (4 + 9 * (n - 1))

theorem hpc2Shares_regCount (n : ℕ) : (hpc2Shares n).regCount = n * (2 + 4 * (n - 1))

theorem hpc2_not_isRobustSNI :
    ¬ IsRobustSNI (hpc2.toGadget (regInterp boolInterp)) hpc2.glitchExt 1
```

HPC2 computes AND, satisfies robust PINI at every order and protects
`n` probes with `n + 1` shares. It declares one random bit per unordered
pair. The size counts register gates too. The proof labels each cone by an
output row or a cross term. It assigns at most one extra index per distinct
internal label. Each pair with an unrequested endpoint has at most one
remaining constraint on the mask shift. The resulting XOR permutation
preserves the joint observation. Boolean privacy gives probing security.
The robust SNI exclusion concerns the fixed two-share `hpc2` only.

```lean
theorem hpc2Shares_two : hpc2Shares 2 = hpc2

theorem hpc2_isRobustPINI (t : ℕ) :
    IsRobustPINI (hpc2.toGadget (regInterp boolInterp)) hpc2.glitchExt t
```

The builder bodies coincide at two shares, so the exclusion also holds
for that member of the family. The two-share proof of robust PINI checks
the cones at order one by kernel reduction and extends to all orders.


```lean
theorem domAnd_not_isRobustProbingSecure :
    ¬ IsRobustProbingSecure (domAnd.combinational.toGadget boolInterp)
      domAnd.combinational.glitchExt (boolEncoding 2) 1

theorem domAndReg_isRobustNI (t : ℕ) :
    IsRobustNI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt t

theorem domAndReg_not_isRobustSNI :
    ¬ IsRobustSNI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt 1

theorem domAndReg_not_isRobustPINI :
    ¬ IsRobustPINI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt 1

theorem domAndRegOut_isRobustSNI :
    IsRobustSNI (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOut.glitchExt 1

theorem domAndRegOut_not_isRobustPINI :
    ¬ IsRobustPINI (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOut.glitchExt 1

theorem hpc2And3Flat_isRobustPINI (t : ℕ) :
    IsRobustPINI (hpc2And3Flat.toGadget (regInterp boolInterp)) hpc2And3Flat.glitchExt t
```

Without registers the cone of output zero includes both shares of the
second DOM input. Registering internal results gives robust NI at all orders
but fails order-one robust SNI. Registering the outputs as well gives
order-one robust SNI. Both registered DOM variants fail order-one robust
PINI. The proofs reduce each one-probe requirement to the corresponding
cone values and check mask shifts in the kernel. The flat three-input
AND uses two HPC2 cells. A surjective wire map, a bijection of tapes and
the output equations transport robust PINI to its 52 gates, including
24 registers.

### 9.10 Random probing

[C4](../directions/C4.md) fixes a finite set `L` of eligible wires. Each
leaks independently with probability `p`. The observer learns the set and
its joint values. A failure means that some two secrets give different
laws. The coefficient at index `i` counts failing subsets of that size.
The results here are kernel proofs. In the source `univ` and `range`
belong to `Finset`.


```lean
def Gadget.secretObs (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) (P : Finset W)
    (s : ι → V) (q : ((i : ι) → enc.Sharing (s i)) × R) : P → V :=
  G.obs P (fun i => (q.1 i).1) q.2

def IsFailureSet [DecidableEq W] (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)
    (P : Finset W) : Prop :=
  ∃ s s' : ι → V, ¬ SameDist (G.secretObs enc P s) (G.secretObs enc P s')

def failureCoeff (F : Finset W → Prop) [DecidablePred F] (L : Finset W) (i : ℕ) : ℕ :=
  ((L.powersetCard i).filter F).card

def failureFn [CommRing K] (F : Finset W → Prop) [DecidablePred F] (L : Finset W) (p : K) : K :=
  ∑ i ∈ range (L.card + 1), (failureCoeff F L i : K) * p ^ i * (1 - p) ^ (L.card - i)

variable (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)

def IsRandomProbingSecure [CommRing K] [LE K] (L : Finset W) (p ε : K) : Prop :=
  failureFn (IsFailureSet G enc) L p ≤ ε

theorem isProbingSecure_iff_failureCoeff [Fintype W] {t : ℕ} :
    IsProbingSecure G enc t ↔ ∀ i ≤ t, failureCoeff (IsFailureSet G enc) univ i = 0
```

Use finite inputs, values and randomness with decidable equality on input
indices, values and wires. On all wires, standard order-`t` security says
exactly that the coefficients through `t` vanish. This follows by testing
whether each filtered family is empty. The polynomial identity uses a
commutative ring. For probability inequalities take
`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`.


```lean
structure HasAmplificationOrder (F : Finset W → Prop) [DecidablePred F] (L : Finset W)
    (d : ℕ) : Prop where
  /-- A failure set of size `d` exists. -/
  coeff_ne_zero : failureCoeff F L d ≠ 0
  /-- No smaller set is a failure set. -/
  coeff_eq_zero : ∀ i < d, failureCoeff F L i = 0

def wires (c : MaskedCircuit σ ι κ nI nO) : Finset (Option (Wire c.inputCount c.size)) :=
  univ.map Function.Embedding.some

theorem IsRandomProbingSecure.leakageDist_le [Nonempty R] {G : Gadget ι κ nI nO V R W}
    {enc : Encoding nI V} (henc : enc.IsSurjective) {L : Finset W} {p ε : K} (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) (h : IsRandomProbingSecure G enc L p ε) (s s' : ι → V) :
    leakageDist G enc L p s s' ≤ ε

theorem hasAmplificationOrder {n : ℕ} [Nonempty ι] [Nontrivial V]
    {c : MaskedCircuit σ ι κ (n + 1) nO} (hc : c.Complete) {I : Interpretation σ V}
    {enc : Encoding (n + 1) V} (henc : enc.IsSurjective)
    (h : IsProbingSecure (c.toGadget I) enc n) :
    HasAmplificationOrder (IsFailureSet (c.toGadget I) enc) c.wires (n + 1)
```

The distance between two joint leakage laws is at most the failure
probability. Condition on the leaking set. A good set contributes zero
distance and any other set contributes at most its probability. For a
complete circuit with inhabited values, `MaskedCircuit.wires` includes
program inputs and gate outputs and omits the constant option.
The first nonzero coefficient is at `n + 1` under the displayed hypotheses.
Privacy against `n` probes excludes all smaller failures. All shares of one
input reveal its secret.

#### Composition with requests for output shares


```lean
def IsThresholdFailure (G : Gadget ι κ nI nO V R W) (t : ℕ) (P : Finset W) : Prop :=
  ∀ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) → ¬ Simulatable (G.obs P) S

def IsRPCFailure (G : Gadget ι κ nI nO V R W) (t : ℕ) (J : κ → Finset (Fin nO))
    (P : Finset W) : Prop :=
  IsThresholdFailure G t (P ∪ G.outWires (outPairs J))

def IsRPC [CommRing K] [LE K] (G : Gadget ι κ nI nO V R W) (L : Finset W) (t : ℕ) (p ε : K) :
    Prop :=
  ∀ J : κ → Finset (Fin nO), (∀ k, (J k).card ≤ t) →
    failureFn (IsRPCFailure G t J) L p ≤ ε

theorem IsRPC.comp [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {R₁ R₂ W₁ W₂ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq W₁]
    [DecidableEq W₂] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {L₁ : Finset W₁} {L₂ : Finset W₂} {t : ℕ} {ε₁ ε₂ : K} (h₂ : IsRPC G₂ L₂ t p ε₂)
    (h₁ : IsRPC G₁ L₁ t p ε₁) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsRPC (G₂.comp G₁) (L₁.disjSum L₂) t p (ε₁ + ε₂)

theorem isRandomProbingSecure (C : GadgetCircuit n V a b) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (h : C.All fun G => G.IsRPC t p ε) {enc : Encoding n V} (henc : enc.IsPrivate t) :
    IsRandomProbingSecure C.toLeaky.gadget enc C.toLeaky.leak p (C.size * ε)
```

Here ports are finite with decidable equality. The simulator may request
up to `t` shares per input regardless of the number of leaks. The failure
bound must hold separately for each permitted output selection. Condition
on the leaks in the second stage, choose the middle request for those leaks
and apply the first-stage bound to that request. Independence and a union
bound add the errors. Induction over sequential and parallel composition
gives `size * ε` with private inputs. This size counts base gadgets.
Rewiring in `GadgetCircuit` has an empty leaking set and costs zero.

#### Exact two-share comparison


```lean
theorem goubinB2A_failureCoeff (hk : 3 ≤ k) (i : ℕ) :
    failureCoeff (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinB2A k).wires i = [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1].getD i 0

theorem goubinSNI_failureCoeff (hk : 3 ≤ k) (i : ℕ) :
    failureCoeff (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinSNI k).wires i =
        [0, 0, 16, 167, 639, 1252, 1707, 1715, 1287, 715, 286, 78, 13, 1].getD i 0

theorem goubinB2A_failureFn_lt_goubinSNI (hk : 1 ≤ k) (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinB2A k).wires p <
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinSNI k).wires p

theorem goubinB2A_isRPC_one_le (hk : 2 ≤ k) {ε : K}
    {L : Finset (Option (Wire (goubinB2A k).inputCount (goubinB2A k).size))}
    (h : IsRPC ((goubinB2A k).toGadget (wordInterp k)) L 1 p ε) : 1 ≤ ε

theorem goubinSNI_isRPC [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K} (k : ℕ)
    (L : Finset (Option (Wire (goubinSNI k).inputCount (goubinSNI k).size))) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) :
    IsRPC ((goubinSNI k).toGadget (wordInterp k)) L 1 p (1 - (1 - p) ^ L.card)
```

The lists give every coefficient for widths at least three, with zero
beyond the end. With all ten or thirteen program wires eligible, the
seven-gate B2A has strictly smaller failure probability than the refreshed
circuit for every positive width and interior probability. The proof
classifies safe subsets by distribution-preserving changes of masks.
Low-three-bit witnesses and finite cover checks establish the exact counts.
For strict comparison the proof partitions the refreshed circuit into ten
inner and three outer wires. The difference includes a positive
`p² * (1 - f)` term, where `f` is the base failure probability, plus
nonnegative terms. The empty set succeeds, so `f < 1`.

```lean
theorem goubinB2A_failureFn_lt_goubinSNI_of_not_out (hk : 1 ≤ k) (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((goubinB2A k).wires \ ((goubinB2A k).toGadget (wordInterp k)).outWires univ) p <
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((goubinSNI k).wires \ ((goubinSNI k).toGadget (wordInterp k)).outWires univ) p
```

Removing both output wires from each set preserves the strict inequality.
The proof removes the corresponding inner indices from both wire lists
and applies the same comparison with the three outer wires still eligible.

Output requests change the comparison. At width at least two the base
circuit already fails the order-one simulation allowance with one requested
output, forcing an error bound of at least one. For the refreshed circuit
SNI suffices when no wire leaks. The probability of any leak bounds its
error. Neither result determines all coefficients for each output request.

### 9.11 Fresh randomness and gate counts for two shares

#### B2A without fresh randomness

[B1](../directions/B1.md) works in `RandomFreeB2A`. A bit probe reads one
Boolean wire. A word probe reads the whole word. In either case the two
input shares are sampled uniformly subject to XOR decoding. The proofs
apply to all widths, including zero.


```lean
def IsRandomFreeB2A (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : Prop :=
  c.randCount = 0 ∧
    IsProbingSecureImpl (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1 c

def ImplementsB2ABits {R W : Type*} (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) : Prop :=
  ∀ x r, (addEncoding 2 (BitVec k)).decode (packShares (G.output x r)) =
    packBits fun i => (boolEncoding 2).decode (x i)

def IsRandomFreeB2ABits (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2) : Prop :=
  c.randCount = 0 ∧ c.WellFormed ∧ ImplementsB2ABits (c.toGadget boolInterp) ∧
    IsProbingSecure (c.toGadget boolInterp) (boolEncoding 2) 1

theorem bitB2A_isRandomFree (k : ℕ) : IsRandomFreeB2ABits (bitB2A k)

theorem bitB2A_size (k : ℕ) : (bitB2A k).size = 6 * (k - 1) - 1

theorem bitB2A_andCount (k : ℕ) : (bitB2A k).andCount = 2 * (k - 1)

theorem wordB2A_isRandomFree (k : ℕ) : IsRandomFreeB2A (wordB2A k)

theorem wordB2A_size (k : ℕ) : (wordB2A k).size = 20

theorem wordB2ATwo_isRandomFree : IsRandomFreeB2A wordB2ATwo

theorem wordB2ATwo_size : wordB2ATwo.size = 6
```

Both implementations retain the second share and compute `goubinPhi` for
the first. The bit circuit moves a fresh input **bit position** into both
branches of each borrow selection. A counting argument pairs assignments
with that bit flipped. The word circuit clears the low bits, uses a shifted
input share in the conversion and corrects the low-bit contribution by a
masked selection. A triangular map of the uniform first share is injective,
so its distribution is unchanged. These are kernel proofs of one-probe
security with no fresh tape coordinates.


```lean
theorem not_isNI_of_subsingleton {R W : Type*} {nO : ℕ} [Nonempty ι] [Fintype R] [Subsingleton R]
    [Nonempty R] (G : Gadget ι ι (n + 2) nO (BitVec k) R W)
    (hG : Implements G (xorEncoding (n + 2) k) (addEncoding nO (BitVec k)) (fun s => s))
    (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t) : ¬ IsNI G t
```

Here `[DecidableEq ι]` is in scope. With at least two input shares, width
at least two, and a nonempty singleton tape, correct word B2A fails every
positive NI order. A deterministic single output wire under NI must be
local to one share per input. Vary two shares of one input. A sum of such
local functions has zero mixed difference, which XOR violates modulo `2^k`.

```lean
theorem not_isNI_bits_of_subsingleton {R W : Type*} [Fintype R] [Subsingleton R] [Nonempty R]
    (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) (hG : ImplementsB2ABits G) (hk : 2 ≤ k) {t : ℕ}
    (ht : 1 ≤ t) : ¬ IsNI G t

theorem wordB2A_refresh_isSNI (k : ℕ) :
    IsSNI (((wordB2A k).toGadget (wordInterp k)).comp
      ((refreshMasks 2 k).toGadget (wordInterp k))) 1
```

For the two-share bit interface the same exclusion holds. Vary only the
low input bits. Each deterministic output bit can depend on at most one
of them, which is incompatible with the carry into bit one. On words,
placing a two-share uniform NI refresh before the zero-randomness circuit
gives SNI at order one. The downstream wire laws follow by averaging over
the refreshed sharing. This is a composition of gadgets.

**Compiled searches.** At width two the searches in
`MaskingTest/Explore/RandomFreeB2A/` excluded up to five word gates and
found a six-gate solution. At width three they excluded up to six word
gates. The width-three bit search excluded up to five additional gates
after a **fixed** five-gate prefix. It gives no exclusion for other prefixes.
These searches compare sets of available wire functions and test each
new wire's distribution. They concern only the specified finite spaces.

#### Which bits can a secure circuit produce?

[X4](../directions/X4.md) uses namespace `RandomFreeB2AAlt`. A wire is a
function of two input words. The inductive rule permits an arbitrary
binary Boolean operation if the new wire stays independent of the secret.


```lean
def Independent [DecidableEq V] (f : WireFn k V) : Prop :=
  ∀ s t : BitVec k, SameDist (fun a => f a (a ^^^ s)) (fun a => f a (a ^^^ t))

def walsh (f : WireFn k Bool) (u v : BitVec k) : ℤ :=
  ∑ a, ∑ b, sign (f a b) * (character a u * character b v)

inductive Reachable : BitFn k → Prop where
  /-- A bit of the first input. -/
  | leftBit (i : ℕ) (hi : i < k) : Reachable (left i)
  /-- A bit of the second input. -/
  | rightBit (i : ℕ) (hi : i < k) : Reachable (right i)
  /-- Combine two derivations and check the new probe. -/
  | combine (op : Bool → Bool → Bool) {x y : BitFn k}
      (hx : Reachable x) (hy : Reachable y) (h : Independent (gate op x y)) :
      Reachable (gate op x y)

def ValidPair (x y : WireFn k (BitVec k)) : Prop :=
  (∀ a b, x a b + y a b = a ^^^ b) ∧ Independent x ∧ Independent y

def Conversion (x y : WireFn k (BitVec k)) : Prop :=
  ValidPair x y ∧ ∀ i < k, Reachable (bit x i) ∧ Reachable (bit y i)

theorem independent_iff_walsh (f : WireFn k Bool) :
    Independent f ↔ ∀ m : BitVec k, m ≠ 0 → walsh f m m = 0

theorem reachable_iff_independent (hk : 0 < k) (f : BitFn k) :
    Reachable f ↔ Independent f

theorem conversion_iff_valid (x y : WireFn k (BitVec k)) :
    Conversion x y ↔ ValidPair x y
```

Independence of a bit is equivalent to vanishing nonzero diagonal Walsh
coefficients. This follows by transforming the counts on XOR fibres.
For positive width independence exactly characterizes reachability.
At width one a single truth table suffices. With at least two bits the
proof builds masked predicates, selects individual points of each fibre
and permutes the fibres so the required points occupy the same rows.
Mapping each independent output word to each of its bits proves the
pair criterion. At width zero there are no bit obligations.


```lean
theorem ValidPair.exists_wordCircuit (h : ValidPair x y) :
    ∃ body : BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId)),
      MaskedCircuit.buildOk 1 2 2 1 0 body = true ∧
      let c := MaskedCircuit.build 1 2 2 1 0 body
      let G := c.toGadget (wordInterp k)
      c.randCount = 0 ∧
      (∀ a (ρ : Fin 0 → BitVec k), G.output a ρ 0 = ![x (a 0 0) (a 0 1), y (a 0 0) (a 0 1)]) ∧
      Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
      IsProbingSecure G (xorEncoding 2 k) 1

theorem wordCircuit_size (k : ℕ) :
    (wordCircuit k).size = if k = 0 then 1 else 2 + 15 * (k-1)

theorem wordCircuit_isProbingSecure (k : ℕ) :
    IsProbingSecure ((wordCircuit k).toGadget (wordInterp k)) (xorEncoding 2 k) 1
```

For `x y : WireFn k (BitVec k)` every valid pair has a secure word program.
The proof implements reachable bits in position zero and packs independent
prefixes. The concrete program isolates successive selector bits and costs
one gate at width zero and `2 + 15 * (k - 1)` otherwise. These are kernel
proofs. They give no general size guarantee for arbitrary pairs.

**Kernel proofs in a test.** The predicate below belongs to
`Masking.RandomFreeB2AAlt.Two`. The two theorems belong to
`MaskingTest.RandomFreeB2AAlt.Minimum` in the separate group.


```lean
def Allowed (basic : Bool) (op : Bool → Bool → Bool) : Prop :=
  basic = false ∨ op = xor ∨ op = and ∨ op = (fun x _ => !x) ∨ op = (fun _ y => !y) ∨
    op = (fun _ _ => false) ∨ op = (fun _ _ => true)

def Fits (basic : Bool) (budget : ℕ) : Prop :=
  ∃ x y, ValidPair x y ∧ ∃ n ≤ budget, Program basic x y n inputs

theorem binary_minimum (n : Nat) : Fits false n ↔ 4 ≤ n

theorem basic_minimum (n : Nat) : Fits true n ↔ 5 ≤ n
```

At width two, with free output selections over all valid pairs, four
binary gates suffice and are necessary. With Boolean constants, NOT,
XOR and AND the minimum is five. The proof maps every candidate to
a table search, excludes smaller budgets by kernel reduction and uses
explicit witnesses for the upper bounds. The separate count of 1,810
reachable functions among 65,536 bit functions in `Two.lean` is a
compiled evaluation.

#### The minimum gate count for two-share A2B

[B3](../directions/B3.md) minimizes the number of word gates for one-probe
security. The input shares A and r have sum s modulo 2^k. The two output
shares must have XOR s for every input and tape. Either output may change.
Each probe reads a whole word. The input experiment samples a uniform
additive sharing of s independently of the tape.

```lean
abbrev A2BCircuit (k : ℕ) : Type := MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2

def IsSecureA2B {k : ℕ} (c : A2BCircuit k) : Prop :=
  IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) 1 c

noncomputable def a2bGateComplexity (k : ℕ) : ℕ∞ :=
  probingComplexity (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) 1
    (fun c : A2BCircuit k => c.size)

theorem a2bGateComplexity_le_iff (k C : ℕ) :
    a2bGateComplexity k ≤ C ↔ ∃ c : A2BCircuit k, IsSecureA2B c ∧ c.size ≤ C

theorem a2bGateComplexity_le_goubin (k : ℕ) (hk : 1 ≤ k) : a2bGateComplexity k ≤ 5 * k + 5

theorem a2bGateComplexity_eq_zero {k : ℕ} (hk : k ≤ 1) : a2bGateComplexity k = 0
```

**Kernel proofs.** The implementation predicate checks the output references
and permits input aliases and omitted sources. Random words have no gate
charge. Constants and unused gates each cost one. A finite upper bound
excludes the empty class, so a circuit attaining the minimum supplies a
witness. A witness conversely bounds the minimum. Goubin's circuit gives
the displayed positive-width bound. At widths zero and one, addition
equals XOR. Forwarding the two private shares uses zero gates.

##### Uniform programs and bounded cost

The type `UniformOp` has the ten operations of the word basis. Each shift
has a fixed natural amount. A constant with integer value z denotes
`BitVec.ofInt k z`. The program fixes the tape length, instructions and
output indices. Its body allocates the tape before emitting the gates.

```lean
structure UniformA2B where
  /-- The number of random words. -/
  randCount : ℕ
  /-- The gates: an operation and the identifiers of its arguments. -/
  gates : List (UniformOp × List WireId)
  /-- The identifiers of the two output shares. -/
  out : WireId × WireId

def UniformA2B.circuit (P : UniformA2B) (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 P.randCount (P.body k)

theorem UniformA2B.size_circuit_eq (P : UniformA2B) (k : ℕ)
    (h : MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) = true) :
    (P.circuit k).size = P.gates.length

def A2BConstantCostQuestion : Prop :=
  ∃ C : ℕ, ∀ k, a2bGateComplexity k ≤ C

def UniformA2BQuestion : Prop :=
  ∃ P : UniformA2B, ∀ k, MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) = true ∧
    IsSecureA2B (P.circuit k)

theorem A2BConstantCostQuestion.of_uniform (h : UniformA2BQuestion) : A2BConstantCostQuestion

theorem a2bConstantCostQuestion_iff :
    A2BConstantCostQuestion ↔
      ∃ C : ℕ, ∀ k, ∃ c : A2BCircuit k, IsSecureA2B c ∧ c.size ≤ C
```

**Kernel proofs.** A successful builder check rules out skipped
instructions. Induction over the list gives exactly one gate per
instruction. Thus a single valid text at every width gives a common
bound equal to its length. Applying the finite witness equivalence at
each width gives the formulation with separate circuits. Both existence
questions remain open.

##### Necessary operations

Here `k : ℕ` is implicit. The three predicates on operations below belong
to `A2BCost.WordOp`. The source opens `A2BCost` for the outer theorems.

```lean
def WordOp.IsAddAffineFn {k : ℕ} : WordOp k → Bool
  | .const _ | .not | .neg | .shl _ | .add | .sub => true
  | .shr _ | .xor | .and | .or => false

def WordOp.IsBitwise {k : ℕ} : WordOp k → Bool
  | .neg | .add | .sub => false
  | .const _ | .not | .shl _ | .shr _ | .xor | .and | .or => true

def WordOp.IsAndOr {k : ℕ} : WordOp k → Bool
  | .and | .or => true
  | .const _ | .not | .neg | .shl _ | .shr _ | .xor | .add | .sub => false

theorem xorNonlinearCount_pos_of_implements (hk : 2 ≤ k) (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) :
    0 < c.xorNonlinearCount

theorem addNonaffineCount_pos (hk : 2 ≤ k) (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hsec : IsProbingSecure (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1) :
    0 < c.countOps (fun op => !WordOp.IsAddAffineFn op)
```

**Kernel proofs.** From width two, correctness requires a negation, AND,
OR, addition or subtraction. The other symbols preserve zero XOR over the
four inputs in {0,1}² with zero tape. The four sums have XOR two.
Correctness and security together require a right shift, XOR, AND or OR.
Otherwise every wire is affine for modular addition, including complement.
For each output, match its value at secrets one and zero. Affinity makes
the difference of those samples a translation that preserves that output
and adds one to the secret. Applying both translations forces the decoded
XOR to be zero at secret two. These tests classify symbols. A single AND
or OR can contribute to both counts.

The trace theorem belongs to `A2BCost`. Its inputs depend on one word.
The source opens `Cslib.Circuits` for programs and wires.

```lean
theorem trace_hasXorDegreeLE {n g : ℕ} (p : Program (wordSignature k) n g)
    (hp : countOps p (fun op => !WordOp.IsBitwise op) = 0) (z : BitVec k → Fin n → BitVec k)
    (hz : ∀ i, IsXorAffine (fun y => z y i)) (w : Wire n g) :
    HasXorDegreeLE (2 ^ countOps p WordOp.IsAndOr)
      (fun y => p.trace (wordInterp k) (z y) w)

theorem not_hasXorDegreeLE_addSplit (hk : 1 ≤ k) :
    ¬ HasXorDegreeLE (k - 1) (fun y : BitVec k => (y &&& (1 : BitVec k)) + (y >>> 1))

theorem le_two_pow_andOrCount (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hb : c.countOps (fun op => !WordOp.IsBitwise op) = 0) :
    k ≤ 2 ^ c.countOps WordOp.IsAndOr

theorem arithCount_pos_of_lt (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hlt : 2 ^ c.size < k) : 0 < c.countOps (fun op => !WordOp.IsBitwise op)

theorem IsSecureA2B.necessary (hk : 2 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c) :
    0 < c.xorNonlinearCount ∧ 0 < c.countOps (fun op => !WordOp.IsAddAffineFn op) ∧
      (2 ^ c.size < k → 0 < c.countOps (fun op => !WordOp.IsBitwise op))
```

**Kernel proofs.** Without negation, addition and subtraction, only AND
and OR can increase the degree bound. Each at most doubles it. Induction
on the program gives the trace bound. Restrict the inputs to the low bit
of y and y shifted right by one. Fix the tape to zero. The top bit of
their sum indicates that every bit of y is one. Successive derivatives
remove one required bit at a time. Together with `hasXorDegreeLE_width`
this gives degree k on that restriction at positive width. The output
XOR preserves the trace bound, which therefore must reach k. Counting
all gates gives the arithmetic condition in the last two theorems.
It permits bounded-size programs that contain arithmetic.

##### Three gates and a bound on random words

```lean
theorem three_le_size_of_isSecureA2B {k : ℕ} (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsSecureA2B c) : 3 ≤ c.size

theorem three_le_a2bGateComplexity {k : ℕ} (hk : 2 ≤ k) : 3 ≤ a2bGateComplexity k
```

**Kernel proofs.** The lower bound covers every layout and tape length.
Security lets a wire attain any of its values at every secret. Fixing one
output value then forces the other output to attain every word. The
four-input XOR argument excludes two outputs each depending on at most
one share. The low two bits exclude a secure first binary gate directly
on both shares. After exchanging the shares if needed, all earlier wires
are r or stay fixed as r varies. A remaining binary gate must combine r
with such a fixed value. The kernel checks each binary operation on the
low two bits, including both orders of subtraction. Correctness or the
output range fails in every case. Earlier shifts can have any amount.

The first theorem below is `A2BCost.output_sources` with implicit k.
The source map counts aliases of the same input once.

```lean
theorem output_sources (hk : 2 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c)
    {w v : Wire c.inputCount c.size} (hw : c.out 0 0 = some w) (hv : c.out 0 1 = some v) :
    let S := (c.program.wireSupport w).image c.src ∪ (c.program.wireSupport v).image c.src
    S.card ≤ c.size + 1 ∧ ∀ j, Sum.inl (0, j) ∈ S

theorem IsSecureA2B.reduce_randomness {k : ℕ} (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsSecureA2B c) :
    ∃ d : A2BCircuit k, IsSecureA2B d ∧ d.size = c.size ∧ d.randCount ≤ c.size - 1
```

**Kernel proofs.** In a g-gate program the union of d distinct supports
has at most g + d sources. Induction replaces the latest gate by its at
most two arguments. Equality forces the supports to be pairwise disjoint.
One output uses both shares. Disjointness would let the proof set the
other output's private coins to zero while preserving the first output.
Correctness would force the other output to be constant, contradicting
its range. The union thus contains at most g + 1 sources, including both
shares. Keep the remaining at most g − 1 coins. Redirect discarded inputs
to an existing share and replace affected gates by zero. Each new probe
matches an old one after projecting the tape. The discarded coordinates
multiply both sample counts by the same factor. The size stays fixed.

##### Two-bit witnesses

```lean
def a2bTwoBit : UniformA2B where
  randCount := 1
  gates := [(.xor, [0, 2]), (.add, [0, 2]), (.xor, [1, 3]), (.sub, [5, 0])]
  out := (6, 4)

theorem a2bTwoBit_size : (a2bTwoBit.circuit 2).size = 4

theorem isSecureA2B_a2bTwoBit : IsSecureA2B (a2bTwoBit.circuit 2)

theorem a2bGateComplexity_two_le : a2bGateComplexity 2 ≤ 4

def a2bTwoBitNoRand : UniformA2B where
  randCount := 0
  gates := [(.shl 1, [0]), (.or, [0, 2]), (.shl 1, [1]), (.xor, [0, 4]), (.and, [2, 5]),
    (.sub, [6, 3])]
  out := (7, 1)

theorem a2bTwoBitNoRand_size : (a2bTwoBitNoRand.circuit 2).size = 6

theorem isSecureA2B_a2bTwoBitNoRand : IsSecureA2B (a2bTwoBitNoRand.circuit 2)

theorem isXorAffine_add_xor_iff (k : ℕ) :
    (∀ A : BitVec k, IsXorAffine (fun r => (A + r) ^^^ r)) ↔ k ≤ 2

theorem a2bTwoBit_not_implements {k : ℕ} (hk : 3 ≤ k) :
    ¬ Implements ((a2bTwoBit.circuit k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s)
```

**Kernel proofs.** Four gates suffice with one fresh word. Six suffice
without a fresh word. Both proofs check the builder, decoded outputs and
the distribution of each single wire by finite reduction. The second
size proof uses the instruction count. XOR with the identity reduces
the affinity test to addition by a constant. From width three, A = 1
violates that test. The four-gate text also fails correctness at every
such width. On A = r = 1 and tape zero the builder trace gives outputs
−1 and 1. Their XOR has low three bits equal to six. The sum gives two.

##### The shortened carry loop

```lean
def shortA2B (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (shortA2BBody k)

theorem shortA2B_size {k : ℕ} (hk : 3 ≤ k) : (shortA2B k).size = 5 * k + 3

theorem shortA2B_output {k : ℕ} (hk : 3 ≤ k) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    ((shortA2B k).toGadget (wordInterp k)).output x ρ 0 =
      ((goubinA2B k).toGadget (wordInterp k)).output x ρ 0

theorem isSecureA2B_shortA2B {k : ℕ} (hk : 3 ≤ k) : IsSecureA2B (shortA2B k)

theorem a2bGateComplexity_le_short {k : ℕ} (hk : 3 ≤ k) :
    a2bGateComplexity k ≤ 5 * k + 3
```

**Kernel proofs.** For k ≥ 3 the circuit uses one random word and saves
one AND and one XOR. In the first round let t be the shifted random
word. The loop parameter is ω = b ⊕ (t AND A). The expression
(t AND r) ⊕ ω ⊕ (t AND A) reduces to (t AND r) ⊕ b. The circuit keeps ω
for later rounds. The proof matches each wire below index 13 with the
same index in Goubin's program and each later wire i with i + 2.
Induction through the loop preserves this relation. It transfers both
outputs and every one-probe law, yielding the stated upper bound.

##### Evidence from finite search

**Compiled evaluations and a paper argument (D).** The search under
`MaskingTest/Explore/A2BCost/` starts with both shares and m fresh words.
It checks input pairs before generating gates. It stores secure wire
functions as bit tables and compares full sets after hashing. At the
first successful positive depth the new wire must pair with an existing
wire to give the secret by XOR. The exhaustive runs below use
`MaskingTest.A2BSearch.expect`. Here G is the gate budget.

| Width | Kernel bounds on the unrestricted minimum | Extra evidence from search and the paper argument |
| --- | --- | --- |
| 0 and 1 | 0 | The input pair succeeds with zero gates. |
| 2 | 3 to 4 | At (m,G) = (5,3) no solution exists in the search space. The minimum over all budgets is four by the paper argument. At (0,6) the first match uses six gates. |
| 3 | 3 to 18 | At (2,4) no match occurs. The unrestricted lower bound from the argument is four. A four-gate circuit could use three coins after reduction. |
| 4 | 3 to 23 | At (2,3) no match occurs. The argument gives at least four gates. All four partitions at (0,5) together exclude five or fewer gates without coins. |

To extend an exclusion to arbitrary layouts, the paper argument merges
aliases and adds missing standard inputs. Each added wire alone has a
secret-independent law. Identity shifts, overshifts and repeated arguments
reduce to wires, constants or a left shift without increasing size.
A shortest solution needs no duplicate function. Adding unused coins
multiplies all old counts and sample sizes by a common factor. The proved
randomness reduction takes any candidate with at most three gates to at
most two coins. Padding then reaches the tested budget at each width.
The enumeration, normalization and padding arguments lack kernel proofs.
The deterministic beam run at width three supplies no exclusion.
The exact minima at widths three and four remain open.

#### A2B with serial and parallel carries

[X3](../directions/X3.md) counts gates and random words in `wordSignature`.
The next three kernel results use namespace `A2BCostAlt.Serial`.


```lean
theorem secure (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (circuit k)

theorem size (k : ℕ) : (circuit k).size = 3 + 14 * (k-1)

theorem randomness_minimum (k : ℕ) :
    probingComplexity (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 MaskedCircuit.randCount = 0
```

Uniform two-share arithmetic input suffices for a one-probe secure A2B
with zero fresh words. The serial circuit stores masked bits of the sum
and the carry update. For a fixed secret the accumulated bits are a
triangular permutation of the second share. The wire invariant proves
one-probe security and the circuit witnesses the lower endpoint zero.


```lean
def fast (k : ℕ) := if k ≤ 1 then Serial.forward k else conversion k

def reuse (k : ℕ) := if k ≤ 1 then Serial.forward k else Reuse.conversion k

def arithmetic : WordOp k → Bool
  | .neg | .add | .sub => true
  | _ => false

noncomputable def restrictedCost (k : ℕ) : ℕ∞ :=
  minCost (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 =>
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s) 1 c ∧ c.countOps arithmetic = 0) MaskedCircuit.size

theorem fast_spec (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (fast k) ∧
    (fast k).randCount ≤ 1 ∧ (fast k).size = (if k ≤ 1 then 0 else gates k) ∧
    (1 ≤ k → (fast k).size < (goubinA2B k).size) ∧
    (fast k).size ≤ 18 + 16 * Nat.clog 2 (k - 2)

theorem reuse_spec (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (reuse k) ∧
    (reuse k).randCount = (if k ≤ 1 then 0 else 1) ∧
    (reuse k).size = (if k ≤ 1 then 0 else Reuse.gates k) ∧
    (reuse k).countOps arithmetic = 0 ∧ (reuse k).size ≤ (fast k).size

theorem restrictedCost_bounds (k : ℕ) :
    ↑(Nat.clog 2 k) ≤ restrictedCost k ∧
      restrictedCost k ≤ ↑(18 + 16 * Nat.clog 2 (k - 2) : ℕ)

theorem reuse_32 :
    Reuse.exponent 32 = 3 ∧ rounds 32 (Reuse.exponent 32) = 4 ∧ (reuse 32).size = 78
```

In `A2BCostAlt`, both parallel circuits forward the inputs at widths zero
and one. At larger widths they square a masked carry update to double
its span, then repeat the resulting update. Positive shifts preserve the
triangular dependence on the mask. Reusing products reduces the count
to 78 gates at width 32. The proof of the lower bound forbids negation,
addition and subtraction. Across all wires each shift can at most double
the bound on the number of source bit positions affecting a given position.
Correctness requires all `k` positions. The unrestricted minimum gate count
does not follow from this argument.

#### One-word SNI and laws of output shares

[X5](../directions/X5.md) uses five XORs and two subtractions. These kernel
results distinguish fixed shares from a uniform sharing of the input secret.


```lean
def oneWordB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let v ← Word.xor b r
  let x ← Word.xor a v
  let u ← Word.sub v a
  let t ← Word.xor u x
  let g ← Word.xor a r
  let p ← Word.sub b g
  let y ← Word.xor p t
  pure [[y, r]]

theorem oneWordB2A_output (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 1 → BitVec k) :
    ((oneWordB2A k).toGadget (wordInterp k)).output x r 0 =
      ![(x 0 0 ^^^ x 0 1) - r 0, r 0]

theorem oneWordB2A_isSNI (k : ℕ) :
    IsSNI ((oneWordB2A k).toGadget (wordInterp k)) 1

theorem oneWordB2A_depth (k : ℕ) : (oneWordB2A k).depth (fun _ => 1) = 4

theorem oneWordB2A_uniform_fixed (x : Fin 1 → Fin 2 → BitVec k) :
    SameDist (fun r => ((oneWordB2A k).toGadget (wordInterp k)).output x r 0)
      (fun y : (addEncoding 2 (BitVec k)).Sharing (xorSum (x 0)) => y.val)

theorem exists_b2a_isSNI_iff (k : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    (∃ (W : Type) (_ : DecidableEq W) (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
      Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) id ∧ IsSNI G 1) ↔
    2 ^ k ∣ Fintype.card R

theorem b2a_sni_randCount_eq_one (k : ℕ) (hk : 0 < k) :
    sniComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1
```

Each internal wire is simulatable from at most one input share. Each output
alone is a permutation of the random word for fixed inputs. The resulting
order-one SNI circuit has unit-cost depth four. A uniform output sharing
requires a tape size divisible by `2^k`. Conversely, partition a nonempty
finite tape of that size into equally sized classes to supply the one-word
construction. For positive width this fixes the SNI minimum at one word.


```lean
variable {ι κ V W R : Type*} {m n : ℕ} [Fintype V] [DecidableEq V]
  [Fintype R] [Nonempty R] [DecidableEq W]
  {G : Gadget ι κ m n V R W} {E : Encoding m V} {F : Encoding n V}
  {f : (ι → V) → κ → V}

theorem IsSNI.uniform_output (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (o : κ) (hs : Function.Surjective (fun x : ι → Fin m → V =>
      f (fun i => E.decode (x i)) o)) (x : ι → Fin m → V) :
    SameDist (fun r => G.output x r o)
      (fun y : F.Sharing (f (fun i => E.decode (x i)) o) => y.val)

theorem IsProbingSecure.uniform_output [Fintype ι] [DecidableEq ι]
    (h : IsProbingSecure G E (n - 1)) (hc : Implements G E F f) (he : E.IsSurjective)
    (o : κ) (hs : Function.Surjective (fun s => f s o)) (s : ι → V) :
    SameDist (fun p : ((i : ι) → E.Sharing (s i)) × R =>
      G.output (fun i => (p.1 i).val) p.2 o) (fun y : F.Sharing (f s o) => y.val)
```

For SNI, output-only projections have equal laws across fixed inputs.
For probing security, equal laws hold after sampling input sharings.
In both proofs the designated output must reach every secret under the
stated hypotheses. The proof compares probabilities on fibres by changing
one output coordinate at a time. It allows different numbers of sharings
for different secrets.


```lean
def shortMaskB2A (d : ℕ) :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec (d + 2)) (BitVec (d + 1)) (Option (Wire 3 9)) where
  wire w x r := ((shortMaskB2ACircuit d).toGadget (wordInterp (d + 2))).wire w x
    (fun _ => r.setWidth (d + 2))
  out := (shortMaskB2ACircuit d).out

theorem shortMaskB2A_implements (d : ℕ) :
    Implements (shortMaskB2A d) (xorEncoding 2 (d + 2)) (addEncoding 2 (BitVec (d + 2))) id

theorem shortMaskB2A_isProbingSecure (d : ℕ) :
    IsProbingSecure (shortMaskB2A d) (xorEncoding 2 (d + 2)) 1
```

At width `d + 2` the nine-gate program can also use a source of `d + 1`
bits for **one-probe** security. The gadget zero-extends the tape value.
The missing top bit cannot affect a lower borrow. The proof checks the
induced distribution on each wire. This changes the tape law at the gadget
interface and gives no SNI witness with that shorter tape.


```lean
def UniformOnSharings [Fintype V] [DecidableEq V] [Fintype R]
    (G : Gadget (Fin 1) (Fin 1) m n V R W) (E : Encoding m V)
    (F : Encoding n V) (f : V → V) : Prop :=
  Nonempty R ∧ E.IsSurjective ∧ (∀ s, Nonempty (F.Sharing (f s))) ∧
  ∀ s : Fin 1 → V, SameDist
    (fun p : ((i : Fin 1) → E.Sharing (s i)) × R => G.output (fun i => (p.1 i).val) p.2 0)
    (fun y : F.Sharing (f (s 0)) => y.val)

theorem IsProbingSecure.compShared (h₂ : IsProbingSecure H F 1) (h₁ : IsProbingSecure G E 1)
    (hu : UniformOnSharings G E F f) (he : E.IsSurjective) (hf : F.IsSurjective)
    (hd : ∀ x r r', G.output x r = G.output x r') :
    IsProbingSecure (H.compShared G) E 1
```

Here `G` has one input and one output, `H` one input, and both use the same
nonempty finite tape. Values are finite with decidable equality. The first
output must be independent of the tape **pointwise**. Its uniform law on
sharings then leaves the joint input to the second stage distributed as
in its own experiment. A single probe belongs to one stage.


```lean
def eval (ps : List (BitVec k × BitVec k)) (s : BitVec k) : BitVec k :=
  ps.foldl (fun a p => (a + p.1) ^^^ p.2) s

theorem circuit_implements (ps : List (BitVec k × BitVec k)) :
    Implements ((circuit ps).toGadget (wordInterp k)) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s i => eval ps (s i))

theorem circuit_isProbingSecure (ps : List (BitVec k × BitVec k)) :
    IsProbingSecure ((circuit ps).toGadget (wordInterp k)) (xorEncoding 2 k) 1

theorem circuit_randCount (ps : List (BitVec k × BitVec k)) :
    (circuit ps).randCount = if ps.isEmpty then 0 else 1

theorem circuit_size (ps : List (BitVec k × BitVec k)) :
    (circuit ps).size = ps.length * (21 + 5 * (k - 1))
```

In `GoubinRounds` each public pair specifies addition then XOR. A nonempty
list needs only one shared word for one-probe security. The empty list
forwards both inputs. The proof applies the shared-tape law inductively
and verifies that the flat program carries the coin through each block.

### 9.12 Four-share refresh

[B5](../directions/B5.md) studies a one-port XOR refresh at order `n - 1`.
These are kernel results. `PrecomputesMasks` is structural. Each mask must
occur on a wire with no path from any input share.


```lean
def IsStrongRefresh {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) : Prop :=
  Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0) ∧
    IsSNI (c.toGadget (wordInterp k)) (n - 1)

def PrecomputesMasks {k n : ℕ} (c : MaskedCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) : Prop :=
  ∃ m : Fin n → Wire c.inputCount c.size, (∀ j, c.usesShares (m j) = false) ∧
    ∀ x r j, (c.toGadget I).output x r 0 j = x 0 j ^^^ (c.toGadget I).wire (some (m j)) x r

theorem exists_refresh_four_three_random_iff (k : ℕ) (hk : 0 < k) :
    (∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = 3 ∧ IsStrongRefresh c) ↔ 2 ≤ k

theorem exists_precomputed_refresh_iff (k : ℕ) (hk : 0 < k) :
    (∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = 3 ∧ PrecomputesMasks c (wordInterp k) ∧ IsStrongRefresh c) ↔ 3 ≤ k

theorem fourRefresh_isSNI (k : ℕ) (hk : 2 ≤ k) :
    IsSNI ((fourRefresh k).toGadget (wordInterp k)) 3

theorem wideRefresh_isSNI (k : ℕ) (hk : 3 ≤ k) :
    IsSNI ((wideRefresh k).toGadget (wordInterp k)) 3

theorem isLeast_randCount_four_one :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ IsStrongRefresh c} 4
```

At positive width three words suffice for four shares exactly from width
two. Requiring precomputed masks raises the threshold to three. At width
one the minimum is four. The 18-gate `fourRefresh` inserts shifts of
already masked shares into the computation of the last mask. Those terms
cancel in the output. The 43-gate `wideRefresh` computes the masks using
random inputs alone. In both proofs, independence conditions on the
linear maps give shifts of the random words preserving the observed wires.
At width two the precomputation exclusion classifies share-free wires by
six possible components. Three random words leave a mask component
unrepresented. Two other components cannot generate it.


```lean
def WordOp.isShr : WordOp k → Bool
  | .shr s => decide (s ≠ 0)
  | _ => false

theorem not_isSNI_of_arity_le {σ : Signature.{0}} {n : ℕ} (hn : 4 ≤ n)
    (I : Interpretation σ Bool) (harity : ∀ op, σ.Arity op + 2 ≤ n)
    (c : MaskedCircuit σ (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hI : Implements (c.toGadget I) (boolEncoding n) (boolEncoding n) (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget I) (n - 1)

theorem isLeast_randCount_four (k : ℕ) (hk : 0 < k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ c.countOps WordOp.isShr = 0 ∧ IsStrongRefresh c} 4

theorem isLeast_randCount_five (k : ℕ) (hk : 0 < k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 5 5,
      c.randCount = r ∧ c.countOps WordOp.isShr = 0 ∧ IsStrongRefresh c} 5
```

For bits the arity restriction applies to **every symbol** of the basis.
Fix the input. Under the bound on randomness each wire is constant or
equals an output share up to complement. One of the outputs cannot come
directly from a random bit. Its first producing gate would derive it from
at most `n - 2` other outputs, contradicting joint uniformity of any
`n - 1`. The low bit of every permitted word operation depends only on
the low input bits when positive right shifts are excluded. Projection
then gives the four- and five-share lower bounds. Ring refresh circuits
supply the matching upper bounds.


```lean
def IsXorAffineObs (obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k) : Prop :=
  ∀ x x' r r' p, obs (fun i j => x i j ^^^ x' i j) (fun q => r q ^^^ r' q) p =
    obs x r p ^^^ obs x' r' p ^^^ obs (fun _ _ => 0) (fun _ => 0) p

def neededShares [DecidableEq ι] [Fintype P]
    (obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k) (l : ι) : Finset (Fin n) :=
  Finset.univ.filter fun j => ¬ ∀ v : BitVec k, ∃ r : Fin m → BitVec k, ∀ p,
    obs (singleShare l j v) r p = obs (fun _ _ => 0) (fun _ => 0) p

theorem MaskedCircuit.isSNI_iff_neededShares {κ : Type*} {nO : ℕ} [DecidableEq ι] [Fintype ι]
    (c : MaskedCircuit (wordSignature k) ι κ n nO) (hc : c.xorNonlinearCount = 0) (t : ℕ) :
    IsSNI (c.toGadget (wordInterp k)) t ↔
      ∀ (P : Finset (Option (Wire c.inputCount c.size))) (O : Finset (κ × Fin nO)),
        P.card + O.card ≤ t → ∀ l,
          (neededShares ((c.toGadget (wordInterp k)).obs
            (P ∪ (c.toGadget (wordInterp k)).outWires O)) l).card ≤ P.card
```

For circuits with zero XOR nonlinear count, a share is necessary precisely
when some change cannot be cancelled by a tape shift. Affinity transports
the cancellation at zero to every input. Adding the shifts for omitted
shares proves sufficiency. This gives the cardinality test above. It does
not verify the specialized elimination code in the test directory.

### 9.13 Verified decisions

[X6](../directions/X6.md) supplies `FastCheck.boolModel` and
`FastCheck.wordModel`. Other interpretations must supply the same verified
interface. These are kernel proofs for **every** order in the chosen model.


```lean
universe u v

class FastCheck.Model (σ : Signature.{0}) (V : outParam Type)
    [Inhabited V] [Fintype V] [DecidableEq V] where
  /-- The meaning of each gate. -/
  interp : Interpretation σ V
  /-- The number of possible values. -/
  radix : ℕ
  /-- The digit for each value. -/
  digit : V ≃ Fin radix
  /-- Compute the least simulation sets for this interpretation. -/
  compile : ∀ {ι : Type u} {κ : Type v} {n o : ℕ} [Fintype ι] [DecidableEq ι] [FinEnum ι]
    (c : MaskedCircuit σ ι κ n o), FastCheck.Support (c.toGadget interp)

variable {σ : Signature.{0}} {ι : Type u} {κ : Type v} {V : Type} {n o : ℕ}
variable [Fintype ι] [DecidableEq ι] [FinEnum ι]
variable [Inhabited V] [Fintype V] [DecidableEq V] [model : FastCheck.Model.{u, v} σ V]

def fastIsProbingSecure (c : MaskedCircuit σ ι κ n o) (enc : Encoding n V) (t : ℕ) : Bool :=
  FastCheck.checkProbing c model.interp model.digit enc t

def fastIsNI (c : MaskedCircuit σ ι κ n o) (t : ℕ) : Bool :=
  (model.compile c).ni t

theorem fastIsProbingSecure_iff (c : MaskedCircuit σ ι κ n o) (enc : Encoding n V) (t : ℕ) :
    fastIsProbingSecure c enc t = true ↔ IsProbingSecure (c.toGadget model.interp) enc t

theorem fastIsNI_iff (c : MaskedCircuit σ ι κ n o) (t : ℕ) :
    fastIsNI c t = true ↔ IsNI (c.toGadget model.interp) t
```



```lean
variable [Fintype κ]

def fastIsSNI (c : MaskedCircuit σ ι κ n o) (t : ℕ) : Bool :=
  (model.compile c).sni t

def fastIsPINI (c : MaskedCircuit σ ι κ n n) (t : ℕ) : Bool :=
  (model.compile c).pini t

theorem fastIsSNI_iff (c : MaskedCircuit σ ι κ n o) (t : ℕ) :
    fastIsSNI c t = true ↔ IsSNI (c.toGadget model.interp) t

theorem fastIsPINI_iff (c : MaskedCircuit σ ι κ n n) (t : ℕ) :
    fastIsPINI c t = true ↔ IsPINI (c.toGadget model.interp) t
```

Probing takes an encoding. NI, SNI and PINI use the compiled support.
The last two require finite output ports and PINI requires a common
share count. These checks decide security of the actual interpreted gadget.
They do not check correctness or layout validity.

**Proof.** Store a circuit evaluation for each assignment and tape.
The row lookup theorem identifies each entry with the wire semantics.
An injective encoding of observations gives exact histograms. Probing
compares secret fibres against the secret decoded from the default tuple,
whose fibre has a sample. NI checks necessary shares for each input.
SNI also tests output requests at the remaining budget by monotonicity.
PINI takes the union of required indices across inputs and charges those
outside the requested output set. Resetting one share detects dependence.
Successive resets prove that the remaining finite support suffices.


```lean
def bitwiseOp : WordOp k → Bool
  | .and | .or | .xor | .not => true
  | .const c => c == 0 || c == BitVec.allOnes k
  | _ => false

theorem bitwise_simulatable_iff (c : MaskedCircuit (wordSignature k) ι κ n o) (hk : 0 < k)
    (h : ∀ j, bitwiseOp (c.program.lines j).op = true)
    (P : Finset (Option (Wire c.inputCount c.size))) (S : ι → Finset (Fin n)) :
    Simulatable ((c.toGadget (wordInterp k)).obs P) S ↔
      Simulatable ((c.toGadget (columnInterp k)).obs P) S

theorem batchedSNI_iff (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (digit : V ≃ Fin q) (t : ℕ) (rowSize probeSize : ℕ+) :
    batchedSNI c I digit t rowSize probeSize = true ↔ IsSNI (c.toGadget I) t
```

In `FastCheck`, positive-width programs passing the displayed symbol test
admit a one-column simulation check. Split a word tape into independent
columns for one implication and project a column of a repeated input for
the other. This reduction concerns simulation. The batched SNI theorem
uses the finite enumeration hypotheses below. Partitioning rows and
requests into positive batches preserves all histogram comparisons.


```lean
variable {σ : Signature.{0}} {ι κ : Type*} {V : Type} {n o q : ℕ}
variable [Fintype ι] [DecidableEq ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
variable [Inhabited V] [Fintype V] [DecidableEq V]
```

**Evidence at fixed sizes.** `MaskingTest/Tools/FastCheck/Cross.lean` has
nine kernel examples and three compiled evaluations. In particular the
kernel checks order-one NI and failure of order-one SNI for `b2aBit 2 3`
and order-one SNI for `b2aBit 2 4` using all residues. The guards accept
`ringRefresh 4 1` at order three, reject `fourRefresh 1` there and accept
`fourRefresh 2` at order two for SNI. The proof of order-three SNI for
widths at least two is independent of those guards.

### 9.14 Results that connect the constructions

The [integration tables](../integration.md) compare the hypotheses. The
following are kernel proofs in `Explore/Joined.lean`, `Explore/Joined2.lean`,
`Explore/Joined3.lean` and `Security/LeastSetBridge.lean`. The loose NI bridge
appears in Section 9.6. The first five groups below use namespace `Joined`.

#### Minima for B2A and Boolean refresh


```lean
theorem b2a_randCount_minima (k : ℕ) (hk : 2 ≤ k) :
    niComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1 ∧
    sniComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1

theorem randCount_ge {n k : ℕ} (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hI : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0))
    (hS : IsSNI (c.toGadget (wordInterp k)) (n - 1)) :
    n - 1 ≤ c.randCount

theorem isLeast_randCount_four_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ IsStrongRefresh c} 3

theorem sniComplexity_xorRefresh_four (k : ℕ) (hk : 2 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k)
      id 3 MaskedCircuit.randCount = 3

theorem sniComplexity_xorRefresh_four_one :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp 1) (xorEncoding 4 1) (xorEncoding 4 1)
      id 3 MaskedCircuit.randCount = 4
```

For two-share B2A at width at least two, the NI lower bound and a one-word
SNI implementation bound both order-one minima by one from both sides.
For refresh, identity on the unique port coincides with copying port zero.
This transfers the general lower bound to `IsStrongRefresh`. The four-share
minimum is three words from width two and four bits at width one.
The proof supplies well-formed witnesses from the 18-gate circuit and the
ring construction. Neither minimum requires a complete input layout.

#### Bounds on the two-share A2B gate minimum

The prefix circuit of Section 9.8 has the ports and encodings of B3.
Its number of rounds is `ksRounds k = max (Nat.clog 2 (k - 1)) 1`.

```lean
theorem isSecureA2B_ksA2B (k : ℕ) : IsSecureA2B (ksA2B k)

theorem a2bGateComplexity_le_ks (k : ℕ) :
    a2bGateComplexity k ≤ ↑(28 * ksRounds k - 3 : ℕ)

theorem a2bGateComplexity_le_min {k : ℕ} (hk : 3 ≤ k) :
    a2bGateComplexity k ≤ ↑(min (5 * k + 3) (28 * ksRounds k - 3) : ℕ)

theorem ksA2B_size_lt_shortBound_iff (k : ℕ) :
    (ksA2B k).size < 5 * k + 3 ↔ 27 ≤ k

theorem a2bGateComplexity_natCast_toNat (k : ℕ) :
    ((a2bGateComplexity k).toNat : ℕ∞) = a2bGateComplexity k

theorem a2bGateComplexity_isBigOAtTop :
    IsBigOAtTop (fun k => (a2bGateComplexity k).toNat) (fun k => Nat.log 2 k)
```

The builder, correctness and probing theorems supply a witness at every
width. Its size uses natural subtraction before the cast. For k ≥ 3
the shortened loop also supplies a witness. The kernel compares the
formulas for k < 27. For k ≥ 27 at most five rounds cost at most 137
gates. For n + 1 rounds with n ≥ 5 the ceiling logarithm gives
2^n < k − 1. Induction gives 28(n + 1) ≤ 5·2^n + 8, which proves the
strict comparison also when the number of rounds increases. The prefix
bound excludes infinity, so conversion to natural numbers loses no
information. Pointwise comparison and `ksA2B_size_isBigOAtTop` give a
logarithmic upper bound. A matching lower bound for the full basis
remains open.

The following statements use `open A2BCostAlt`. For the original parallel
circuit, e is the ceiling base-two logarithm of ⌈(k − 2)/7⌉. With shared
products take zero for k < 8 and the maximum of one and that exponent
otherwise. In each case m = ⌈(k − 2)/2^e⌉ with natural subtraction.
The original count is 13 + 16e + 5m. The shared count is 9 for m = 0,
13 + 5m for positive m and e = 0, and 10 + 16e + 5m otherwise.

```lean
theorem isSecureA2B_fast (k : ℕ) : IsSecureA2B (fast k)

theorem a2bGateComplexity_le_fast (k : ℕ) :
    a2bGateComplexity k ≤ ↑(if k ≤ 1 then 0 else gates k : ℕ)

theorem isSecureA2B_reuse (k : ℕ) : IsSecureA2B (reuse k)

theorem a2bGateComplexity_le_reuse (k : ℕ) :
    a2bGateComplexity k ≤ ↑(if k ≤ 1 then 0 else Reuse.gates k : ℕ)

theorem reuse_le_min {k : ℕ} (hk : 3 ≤ k) :
    Reuse.gates k ≤ min (5 * k + 3) (28 * ksRounds k - 3)

theorem a2bGateComplexity_bounds {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ a2bGateComplexity k ∧ a2bGateComplexity k ≤ ↑(if k = 2 then 4 else Reuse.gates k : ℕ)
```

Both X3 specifications give the required predicate directly. Each
selected circuit forwards both shares below width two. Sharing products
never increases the original count, which meets the linear bound.
At width three the kernel compares the sizes directly. For k ≥ 4 the
round count R is at least two. The X3 logarithmic bound gives at most
18 + 16R ≤ 28R − 3 gates. Thus the best upper bound among these circuits
uses four gates at width two and the shared count at larger widths.
At width 32 the bounds on the full minimum are 3 and 78.

```lean
theorem two_mul_clog_le_size {k : ℕ} (c : A2BCircuit k) (ha : c.countOps arithmetic = 0)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) : 2 * Nat.clog 2 k ≤ c.size

theorem restrictedCost_bounds (k : ℕ) :
    max (a2bGateComplexity k) ↑(2 * Nat.clog 2 k : ℕ) ≤ restrictedCost k ∧
      restrictedCost k ≤ ↑(if k ≤ 1 then 0 else Reuse.gates k : ℕ)
```

Without arithmetic, `A2BCostAlt.shift_lower_bound` forces at least
`Nat.clog 2 k` shifts. The B3 degree proof requires at least that many
AND or OR gates. Case analysis on the operation proves disjointness.
`A2BCost.countOps_add_le` adds the two counts. Correctness alone suffices
for this size bound. Minimizing over the restricted secure class also
preserves the unrestricted lower bound. The shared-product circuit has
no arithmetic gates and witnesses the upper bound. Neither constant-cost
question in Section 9.11 follows from this restricted lower bound.

**Kernel proofs in tests.** `MaskingTest/Tools/FastCheck/Cross2.lean`
uses `fastIsProbingSecure_iff` with `addEncoding 2 (BitVec k)` at order one.
Kernel reduction confirms security of both width-two witnesses and
`shortA2B 3`. It rejects the width-two program that outputs the sum and
zero. The first output reveals the secret. These decisions concern
individual circuits. They supply no certificate of search completeness.

#### Cost of matching two output shares


```lean
def MatchesShares (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (b : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2) : Prop :=
  b.WellFormed ∧ ∀ x r ρ, (b.toGadget boolInterp).packWords.output x r 0 =
    (c.toGadget (wordInterp k)).output x ρ 0

theorem le_andCount_of_matchesShares
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2}
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) id)
    {b : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2}
    (hb : MatchesShares c b) : k - 1 ≤ b.andCount

theorem minCost_of_keepsSecond
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2}
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) id)
    (keep : ∀ x ρ, (c.toGadget (wordInterp k)).output x ρ 0 1 = x 0 1) :
    minCost (MatchesShares c) MaskedCircuit.andCount = (k - 1 : ℕ)

theorem ksA2B_bitCost (k : ℕ) :
    minCost (MatchesShares (ksA2B k)) MaskedCircuit.andCount = (k - 1 : ℕ)

theorem fast_bitCost (k : ℕ) :
    minCost (MatchesShares (fast k)) MaskedCircuit.andCount = (k - 1 : ℕ)

theorem reuse_bitCost (k : ℕ) :
    minCost (MatchesShares (reuse k)) MaskedCircuit.andCount = (k - 1 : ℕ)

theorem wordAnd_upper (k : ℕ) (hk : 4 ≤ k) :
    (ksA2B k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1) ∧
    (fast k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1) ∧
    (reuse k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1)

theorem ksA2B_wordAnd_lt_bitBound :
    (ksA2B 64).countOps (fun op => decide (op = WordOp.and)) = 46 ∧ 46 < 64 - 1
```

`MatchesShares` requires both outputs to agree for **all** tapes of both
programs. Correctness transfers to the packed bit circuit. A correct A2B
that preserves the second share fixes the first as the sum masked by the
second. An optimal bit adder followed by XOR realizes that pair without
further ANDs. This proves the exact `k - 1` bit minima for the prefix,
fast and product-reusing circuits, including widths zero and one.
There is no security condition on the bit intermediates. The word bound
uses the prefix count and the other two sizes. At width 64 the prefix
program uses 46 word ANDs while the bit minimum is 63.

#### Cancellation and uniform output

The definitions of `MixedPINI.FixesShare`, `Encoding.IsCancellative`,
`Encoding.IsShareBijective` and `HasUniformOutput` use the following tests.

```lean
def FixesShare {n : ℕ} {V : Type*} (enc : Encoding n V) : Prop :=
  ∀ (j : Fin n) (y y' : Fin n → V), enc.decode y = enc.decode y' → (∀ i, i ≠ j → y i = y' i) →
    y = y'

def Encoding.IsCancellative (enc : Encoding n V) : Prop :=
  ∀ (y z : Fin n → V) (i : Fin n), (∀ j, j ≠ i → y j = z j) → enc.decode y = enc.decode z → y = z

def IsShareBijective (enc : Encoding n V) : Prop :=
  ∀ (j : Fin n) (x : Fin n → V), Function.Bijective fun a => enc.decode (Function.update x j a)

def HasUniformOutput [Fintype V] (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (l : κ)
    (enc : Encoding nO V) (s : V) : Prop :=
  SameDist (fun r => G.output x r l) (fun y : enc.Sharing s => y.1)
```


```lean
theorem fixesShare_iff_cancellative (F : Encoding n V) :
    MixedPINI.FixesShare F ↔ F.IsCancellative

theorem cancellative_iff_shareBijective [Finite V] (F : Encoding n V) :
    F.IsCancellative ↔ F.IsShareBijective
```

The first equivalence reorders the arguments. Fixing the other shares
turns cancellation into injectivity of a self-map of the alphabet.
Finiteness makes this map bijective.


```lean
variable [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]
  {G : Gadget ι κ m n V R W} {E : Encoding m V} {F : Encoding n V}
  {f : (ι → V) → κ → V}

theorem uniform_of_outputsSimulatable (h : OutputsSimulatable G (n - 1))
    (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    IsUniform fun r =>
      (⟨G.output x r o, hc x r o⟩ : F.Sharing (f (fun i => E.decode (x i)) o))

theorem uniform_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    IsUniform fun r =>
      (⟨G.output x r o, hc x r o⟩ : F.Sharing (f (fun i => E.decode (x i)) o))

theorem hasUniformOutput_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    HasUniformOutput G x o F (f (fun i => E.decode (x i)) o)

theorem uniform_restrict_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (hF : F.IsCancellative) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform fun r => T.restrict (G.output x r o)

theorem uniform_except_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (hF : MixedPINI.FixesShare F) (hE : E.IsSurjective) (o : κ)
    (hf : Function.Surjective fun s => f s o) (x : ι → Fin m → V) (j : Fin n) :
    IsUniform fun r (i : {i // i ≠ j}) => G.output x r o i.val
```

Simulation of the output projections alone suffices for a uniform valid
sharing at every fixed input when the port reaches every secret on actual
sharings. SNI supplies those projections. The proof applies the projection
lemma for nonempty tapes and evaluates zero counts for empty tapes.
Mapping the sharing subtype to its underlying tuple gives the output law.
Cancellation gives uniform proper projections. Reindexing the complement
of a singleton yields the deletion formula. Surjectivity matters. With a
constant zero function and two Boolean output shares fixed at zero,
the valid pair of two ones is never sampled.


```lean
theorem b2a_uniform {k : ℕ}
    {C : Gadget (Fin 1) (Fin 1) (m + 1) (n + 1) (BitVec k) R W}
    (h : IsSNI C n) (hc : Implements C (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) (x : Fin 1 → Fin (m + 1) → BitVec k) :
    SameDist (fun r => C.output x r 0)
      (fun y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0)) => y.val)

theorem xorRefresh_uniform {k : ℕ}
    {C : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (h : IsSNI C (n - 1))
    (hc : Implements C (xorEncoding n k) (xorEncoding n k) id)
    (x : Fin 1 → Fin n → BitVec k) :
    HasUniformOutput C x 0 (xorEncoding n k) (xorSum (x 0))

theorem refresh_uniform_restrict [Nonempty V] {C : Gadget (Fin 1) (Fin 1) n n V R W}
    (h : IsSNI C (n - 1)) (hc : Implements C F F id) (hF : F.IsShareBijective)
    (x : Fin 1 → Fin n → V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform fun r => T.restrict (C.output x r 0)
```

B2A may have different positive input and output share counts. Boolean
refresh also includes zero shares, where there is one possible tuple.
For a general refresh over a nonempty finite alphabet, bijectivity in
each share yields surjectivity when a proper subset exists. The preceding
projection theorem then applies.

#### Equality of outputs and equality of programs


```lean
theorem randomFree_output_eq (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 0 → BitVec k) :
    ((RandomFreeB2A.wordB2A k).toGadget (wordInterp k)).output x r 0 =
      ((RandomFreeB2AAlt.wordCircuit k).toGadget (wordInterp k)).output x r 0

theorem wordCircuit_isRandomFree (k : ℕ) :
    RandomFreeB2A.IsRandomFreeB2A (RandomFreeB2AAlt.wordCircuit k)

theorem oneRand_program_ne (k : ℕ) :
    @Ne (Program (wordSignature k) 3 7) (goubinB2AOneRand k).program (oneWordB2A k).program

theorem oneRand_output_eq (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 1 → BitVec k) :
    ((goubinB2AOneRand k).toGadget (wordInterp k)).output x r 0 =
      ((oneWordB2A k).toGadget (wordInterp k)).output x (fun _ => x 0 1 ^^^ r 0) 0
```

The two zero-randomness word programs agree on both outputs. Substituting
the two output formulas proves equality. The second program satisfies
the first specification by its own validity, correctness and probing
proofs. The two seven-gate programs read different input shares at the
first XOR. XORing the coin with the second input share makes their output
pairs equal. These equalities alone say nothing about intermediate probes.

#### Three descriptions of necessary shares


```lean
noncomputable def leastShares (obs : (ι → Fin n → V) → R → Ω) : ι → Finset (Fin n) := by
  classical
  exact fun i => Finset.univ.filter fun j => ∀ S, Simulatable obs S → j ∈ S i

theorem FastCheck.leastShares_eq_simSupport [Fintype R] [DecidableEq Ω]
    (obs : (ι → Fin n → V) → R → Ω) :
    FastCheck.leastShares obs = simSupport obs
```



```lean
variable {P : Type*} {k m : ℕ} [DecidableEq ι] [Fintype ι] [Fintype P]
  {obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k}

theorem neededShares_eq_simSupport (h : IsXorAffineObs obs) :
    neededShares obs = simSupport obs

theorem neededShares_eq_leastShares (h : IsXorAffineObs obs) :
    neededShares obs = FastCheck.leastShares obs
```

A coordinate that can change the law belongs to every simulation family.
When it cannot, all the other coordinates suffice. Thus the intersection
equals `simSupport` even for infinitely many input ports. With the stated
finite indices and XOR-affine observations the cancellation family itself
is least, so it equals both families. This includes zero width and zero
random words.

### 9.15 Evidence from the reviews

[X1](../reviews/X1.md) examines counting, simulation, wiring, the builder,
cost units and audit coverage. `MaskingTest.Review.X1.missing_input` uses
the same random bit for both outputs of a constant-zero circuit. It proves
valid outputs and one-probe security despite a missing input share.
`MaskingTest.Review.X1.zero_width_sni` proves SNI at every order because
zero-width words have only one value. Both are kernel proofs. The inventory
in `Trust.lean` is a compiled comparison of the audit selector with the
imported constants.

The zero-width theorem is stated for small types. For any two inputs,
each observed word has the same value. Thus the empty family simulates
every request.

```lean
theorem zero_width_sni {ι κ R W : Type} [Fintype R] [DecidableEq W] {m n : ℕ}
    (G : Gadget ι κ m n (BitVec 0) R W) (t : ℕ) : IsSNI G t
```

[X2](../reviews/X2.md) examines derivations in the research notes, including
degree arguments, simulation, multiplication, uniformity and extended
observations. These test theorems are kernel proofs.


```lean
theorem refresh_words (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1))
    (hk : 1 ≤ k)
    (ok : Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k) (xorEncoding (n+1) k) id)
    (secure : IsSNI (c.toGadget (wordInterp k)) n) : n ≤ c.randCount

theorem infinite_rows :
    ∃ G : Gadget ℕ Empty 3 0 Bool Unit ((ℕ × Fin 3) ⊕ Unit),
      (∀ i j, ∃ w, ∀ x r, G.wire w x r = x i j) ∧
      (∀ P : Finset ((ℕ × Fin 3) ⊕ Unit), P.card ≤ 2 → ∃ S : ℕ → Finset (Fin 3),
        (∀ i, (S i).card ≤ 2) ∧ Simulatable (G.obs P) S) ∧ ¬ IsNI G 2
```

`MaskingTest.Review.X2.refresh_words` deletes one output and counts the
remaining uniform tuples, proving the lower bound for `n + 1` shares.
`MaskingTest.Review.X2.Support.infinite_rows` gives an infinite input
example with all projections visible, loose allowance two and failure of
tight NI at order two. Its extra wire tests eventual equality. The finite
guards on small arithmetic, fan-out and conversion instances in the review
directory cover just those instances.

## 10. Trust

### 10.1 The policy

A theorem in the library `Masking` can use the axioms `propext`, `Classical.choice`, and `Quot.sound` only.
These are the usual axioms of Lean and Mathlib.
The source policy excludes proof gaps, additional axioms, native and bit-vector decision oracles,
unsafe declarations and external implementations. The audit checks axiom dependencies.
It cannot certify that a circuit matches a paper, or that a physical device implements the model.

### 10.2 The audit

`Audit.lean` imports `Masking`. For each imported constant it looks up the defining
module with `Lean.Environment.getModuleIdxFor?`. It selects every constant whose
module has root `Masking`, including private declarations, generated proofs, instances,
constructors and recursors. Namespace spelling and declaration kind do not restrict
the selection. `Lean.collectAxioms` follows transitive dependencies in the compiled
environment. It counts dependence on `sorryAx` separately from dependence on other
axioms outside the three permitted ones.

```text
declarations examined: 10989
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

Either violation causes failure. `--list` lists both kinds and `--sorry` limits the
detail listing. The audit does not replay the kernel, inspect source syntax or check
files outside the import closure. The [index](theorems.md) counts public theorems with
source locations separately and gives their individual axiom dependencies.

### 10.3 Proofs and evaluations in tests

The two group files import 101 distinct individual modules. Together they account for
103 test modules. Tests lie outside the library audit. The kernel checks their theorems
and examples. The compiler executes `#guard` and `#eval` for the specified finite cases.
A successful cached build can replay earlier output.

| Target | Individual modules | Coverage and evidence |
| --- | ---: | --- |
| `MaskingTest` | 86 | Default build passed. It includes the base circuit and security checks, network and conversion tests, lower bounds, model checks, reviews and decision comparisons. Four B3 modules and the Cross2 kernel examples belong here. It compiles the benchmark entry point without running it. |
| `MaskingTest.Slow2` | 15 | This group includes the longer refresh, multiplication, random probing, search and decision checks, width-two gate minimum proofs and the audit inventory. The seven B3 searches passed by name. The group imports elaborated against existing compiled modules. See the [integration checks](../integration.md). |

The inventory imports the audit entry point. The benchmark defines its own entry
point, so they belong to different groups. Each decision in the left column
comes from `MaskingTest/Security.lean` in the default group. The right column
identifies the kernel proofs that cover those parameters.

| Decision (evaluated) | Theorem for more parameters |
| --- | --- |
| `domAnd` is SNI and probing secure for the order 1, and not PINI for the order 1 | `domAnd_isSNI`, `domAnd_isProbingSecure`, `domAnd_not_isPINI`. They prove the same facts. `domAnd` has no parameter. |
| `domAnd` is not SNI for the order 2 | Apply `IsSNI.lt_of_implements` to the nonconstant decoded AND. See Appendix A. |
| `goubinB2A 2` is probing secure for the order 1 | `goubinB2A_isProbingSecure`, for each `k` |
| `goubinB2A 1` is NI for the order 1 | `goubinB2A_isPINI_iff_order` and `IsPINI.isNI` give NI at every order for `k ≤ 1`. |
| `goubinB2A 2` is not NI for the order 1 | `goubinB2A_not_isNI`, for `2 ≤ k` |
| `goubinA2B 2` is probing secure for the order 1 | `goubinA2B_isProbingSecure`, for each `k` |
| `goubinSNI 2` is SNI for the order 1 | `goubinSNI_isSNI`, for each `k` |
| `xorGadget 2 1` is NI and PINI for the order 2 | `xorGadget_isNI`, `xorGadget_isPINI`, for each `n`, `k`, `t` |
| `xorGadget 2 1` is not SNI for the order 1 | `xorGadget_not_isSNI`, for `1 ≤ n` and `1 ≤ k` |
| `bczB2A 2 2` is SNI for the order 1 | `bczB2A_isSNI`, for the order `n - 1` with `1 ≤ n` |
| `bczB2A 2 2` is not SNI for the order 2 | `IsSNI.lt_of_implements` excludes order `n` when `1 ≤ n` and `1 ≤ k`. |

The one-probe SNI checks for `refreshMasks 2 2` and `refreshMasks 3 1` in
`MaskingTest/Slow.lean` concern a smaller budget than the three-share failure at order two.

## 11. Related work

This section is a summary of the literature notes in [docs/research](../research/README.md). The date of the search is 2026-12-27.
The labels describe the original search. **V** indicates text read to the stated extent,
**R** a result restated by another source, **A** an abstract, **S** a search result,
and **D** a project derivation. D makes no publication claim.
In note 03, V also includes the text of a thesis or a book chapter of an author that contains the paper.
**No external source was opened for this report.** The search did not build the developments that it read (research note 01).

### 11.1 Results of the search

- The search of this project found no earlier machine-checked proof, in any proof assistant, of the B2A conversion or the A2B conversion of Goubin.
- The search of this project found no earlier machine-checked proof of a high-order conversion between Boolean masking and arithmetic masking for each `n`.
- The search of this project found no earlier machine-checked lower bound for masking. Section 9.5 gives the exact models of the local proofs.

A search that finds nothing is not a proof that nothing exists.

### 11.2 Proof assistants

| Work | System | Contents | Relation to this library | Label |
| --- | --- | --- | --- | --- |
| cslib-frontier, masking directory (December 2026) | Lean 4 | Probing security, NI, SNI, PINI, ISW multiplication over finite commutative rings and ISW refresh over finite additive groups with SNI at each order, fixed composition patterns and probability mass functions on traces | The directory covers ISW and composition. The search found no conversion for masking or gate-level circuit there. | V |
| cslib-frontier, multi-party computation | Lean 4 | Share conversions between bit strings and `ZMod (2^k)` | The conversions use related algebra. The model protects the view of a party. | V for the file headers only |
| FreeHold (2026) | Rocq | Gate-level model with glitches and transitions, DOM and HPC gadgets and a compiler theorem over `GF(2)` | Section 9 covers glitch cones and transition maps in Lean. No equivalence of the two models was checked. | V for the file headers and the theorem statements |
| Iskander, Kirah, 5 papers (2026) | Lean 4 | Arithmetic masking over `ZMod q` for the first order, with counting | No Boolean masking and no conversion. Their notion "PF-PINI" is not PINI. | V |
| DeepMind formalization of Zaccaria, arXiv 2303.00580 (2026) | Lean 4 | Simulatability and PINI for Boolean gadgets. The masked XOR is PINI for each order. The two-domain DOM multiplication fails PINI. | The same two facts as `xorGadget_isPINI` and `domAnd_not_isPINI`, in a different model. No conversion. | V |
| ePrint 2026/2510 | Rocq, EasyCrypt | A compiler that keeps probing security, NI, SNI, and PINI | A different subject: compilation | S |
| Barthe et al., Eurocrypt 2015 | A tool on EasyCrypt | Probing security for fixed orders | No result for each order | V through a later paper |
| Barthe et al., CCS 2016 | EasyCrypt | SNI of the multiplication and of the refresh for each order | The gadgets of Sections 6.3 and 6.4 | S for the paper. V through the thesis of Belaïd. The search did not find the proof scripts. |
| Kura, Takashima, arXiv 2605.23316 | Logic on paper | NI and SNI proof rules. ISW is SNI for each order. | Not machine-checked | V |

Thus the ISW multiplication, the SNI refresh, the relations between the notions, and composition for fixed patterns are not specific to this library.

### 11.3 Automated tools

Automated tools examine a fixed number of shares.

- **CheckMasks** (Coron 2018) examined SNI of a high-order B2A conversion for 2 to 5 shares. It uses the affine property of Goubin as a trusted rule (research note 01, V). Research note 02 does not confirm the largest `n`, because the README file of the tool does not give it.
- **Coco** (Gigerl, Primas, and Mangard 2023) examined the B2A conversion of Goubin at 16 bits and a second-order A2B conversion at 4 bits, on netlists (research note 01, V).
- **HOME** (Gao et al.) accepted the high-order B2A of Bettale, Coron and Zeitoun for orders 1 to 4. The check covered probing security only (research note 02, V).
- **maskVerif** with the rules of Pauls (2023) covers the first-order B2A of Goubin and of Coron. The thesis has a proof on paper that the B2A conversion of Goubin is probing secure and not NI (research note 01, V).

`bczB2A_isSNI` is a theorem for each `n ≥ 1` and each `k`. It proves SNI in the model of Section 2. It does not replace a tool that examines a netlist with glitches.

### 11.4 Limits of the literature notes

- The ePrint archive, TCHES, Springer, ACM, and HAL refused automated access. Many items come from abstracts, search results, or later papers.
- Note 02 did not read the full texts of Goubin 2001, Coron 2017 or BCZ 2018. The V
  labels in note 03 permit a thesis or book chapter of an author. The local proofs
  establish the Lean statements independently of these attributions.

### 11.5 The nearest results for each part

This table gives, for each part of the library, the nearest published or formal results of the research notes.

| Part of the library | Nearest results | Note and label |
| --- | --- | --- |
| `simulatable_iff_exists_simulator` | Belaïd, thesis, Definition 11 and Lemma 2 | 03, V |
| Definitions of NI, SNI, PINI | Cassiers, Standaert 2020, Definitions 3 to 5 | 03, V |
| Definition of probing security | Cassiers, Standaert 2021, Definition 11 | 03, V |
| `refreshMasks_isNI`, `refreshMasks_three_not_isSNI` | Belaïd, thesis, Section 4.3.1: `RefreshMasks` is NI, and it is not SNI for `t ≥ 2` | 03, V |
| `IsNI.comp_refresh` | Lemma 4 in Belaïd's thesis gives SNI from two SNI gadgets. The cslib-frontier development proves a fan-out rule with refresh. | 03, V and 01, V |
| Composition of NI and SNI | Cassiers and Standaert 2020, Proposition 1. Section 9.7 gives the Lean path condition and output selection. | 03, V |
| PINI | Cassiers, Standaert 2020, Propositions 2 to 5 | 03, V |
| `fullRefresh_isSNI`, `iswMul_isSNI` | Barthe et al. 2016 in EasyCrypt and cslib-frontier in Lean 4 | 01, S and V |
| Conversions of Goubin | Pauls 2023 on paper. Coco and HOME for fixed parameters. | 01 and 02, V |
| `bczB2A_isSNI` | Bettale, Coron, Zeitoun 2018, Lemma 7 and Theorem 2, on paper. CheckMasks for 2 to 5 shares. | 03 and 01, V |
| Multiplication randomness | Belaïd et al. 2016 give bounds for multiplication over `GF(2)` in a compression model. The Lean NI bound counts uniform ring elements for pointwise correct multiplication. | 04, V through the thesis of Thillard |
| Extended probes | Note 03 §4 describes glitch cones and composition. The Lean rule follows marked inputs of two stages. Transition maps have separate elementary laws. | 03, R for the glitch model and composition, V for the transition results of Cassiers and Standaert 2021 |
| Random probing | Note 03 §§1.16 and 3.5 discuss failure probability and random probing composability. Section 9 gives a conditional composition bound and exact results for two concrete circuits. | 03, V through the sources listed there |

## 12. Limits of the model

**Observations.** The standard definitions quantify over fixed sets chosen before
execution. A word probe reads every bit. An addition gate has no observable internal
carry unless the program constructs the carry explicitly. A table operation exposes
the wires specified by its signature. Neither model supplies a compiler guarantee.

**Glitches and transitions.** A register circuit describes a single acyclic execution.
An extended probe reads stable inputs to the combinational cone. At a register it
reads the register output. Marking a computing gate as a register can hide its
unregistered result. The explicit unary register operation keeps the preceding wire
available. The caller supplies any previous-cycle map. The library has basic
transition laws, with no clock assignment, concrete transition-secure sequential
gadget, O-PINI composition theorem or register minimum. The two-stage flat circuit
rule needs a wire map. There is no general compiler from networks to registered circuits.

**Random probing.** Each wire in a specified finite set leaks independently at a
common probability. Failure means that some two secrets have different observation
laws. Complete recovery is unnecessary. The statistical distance bound uses a
surjective decoder, nonempty tape and probabilities in the unit interval. This
model does not establish security for adaptive probes, arbitrary noisy channels,
physical coupling or computationally bounded observers.

**Randomness and composition.** Standard circuits use independent uniform values
of the data type. A semantic gadget can use another finite tape type. The counting
relations on empty experiments have the limits in Section 3. Product tapes model
independent stages. Sharing a tape requires a separate proof. The base sequential
NI and SNI rules have one middle sharing. Networks use explicit graph hypotheses.
Standard PINI has a common share count. Domain-labelled PINI requires compatible
interfaces. Binary intersection of simulation families holds on the full input
product. Existence of a least family can fail with infinitely many input ports.

**Implementations and costs.** The base Goubin programs have two shares.
The higher-order conversions in Section 9 use other programs. The bit AND bounds
apply to packed Boolean ports. They do not directly constrain word AND counts.
A minimum for correct outputs alone has no internal security requirement.
The verified decisions concern the four standard notions on finite instances.
They do not certify the specialized test programs for cones, failure coefficients,
mask searches or timing measurements.

## 13. Differences between the texts and the Lean statements

The restrictions in the last column determine the scope of each result.
For publications, Section 11 gives the evidence available in the research notes.

| Text | Point to distinguish | Lean statement or witness |
| --- | --- | --- |
| [README](../../README.md), row D | The row counts selected results. | The [index](theorems.md) covers 512 library theorems and 20 test theorems. The public library count with source locations is 2,562. |
| [Security tests](../../MaskingTest/Security.lean), comment on one-bit B2A | The width-zero case also satisfies NI. | `goubinB2A_isPINI_iff_order` and `IsPINI.isNI` give NI at every order for both widths zero and one. At width two `goubinB2A_not_isNI` excludes order one. |
| [A1](../directions/A1.md), four shares | The general lower bound leaves attainability open. | `Joined.sniComplexity_xorRefresh_four` gives three words for widths at least two. `Joined.sniComplexity_xorRefresh_four_one` gives four bits at width one. |
| [A3](../directions/A3.md), infinite inputs | The existential examples specify a particular infinite type. | `exists_not_exists_isLeast_simulatable` uses natural-number input ports, one Boolean share per port and a singleton tape. The intersection in `FastCheck.leastShares_eq_simSupport` still exists. It need not simulate. |
| [B1](../directions/B1.md), order-one minima | Its refresh composition is semantic. The cost question concerns a single program. | `Joined.b2a_randCount_minima` gives one word for both NI and SNI when `k ≥ 2`. The SNI minimum alone holds at every positive width. |
| [B3](../directions/B3.md), width-two A2B | The exact minimum uses compiled evaluation and a paper argument. | The kernel proves `three_le_a2bGateComplexity` from width two and `a2bGateComplexity_two_le` at width two. The upper bound of six without fresh words concerns a separate budget. |
| [C1](../directions/C1.md), arbitrary fan-out | The number of available sharings is unrestricted within finite types. | `Network.isPINI` needs `[Fintype κ]`. `Network.isPINI_select` also needs `[Fintype μ]`. The NI rule using single use requires at most one output per cell. `swapXor_not_isNI` witnesses the need for that condition. |
| [C2b](../directions/C2b.md), XOR nonlinearity | The operation classifier counts symbols. | `ksA2B_xorNonlinearCount` counts negative tags. `ksA2B_andGateCount` counts word AND symbols directly. For example a one-bit subtraction computes XOR and still has a negative tag. |
| [README](../../README.md), row C2b | The two table results are presented over their common range. | `ctA2B_isProbingSecure` holds for every chunk width and count. `debraizeA2B_not_isProbingSecure` requires `1 ≤ c` and `2 ≤ n`. |
| [C2c review](../reviews/C2c.md), full conversion | The general multi-bit security result is available. | For `k ≥ 1` and `q ≠ 0`, `secB2A_isTotalSNI`, `secB2A_isSNI` and `secB2AWord_isSNI` give order `n - 1`. |
| [C3](../directions/C3.md), robust composition | The number of middle sharings in robust PINI can be any finite number. | `IsRobustPINI.comp` requires finite middle and output ports, a determining upstream extension and correct marks for downstream input wires. The NI and SNI rules here require one middle sharing. |
| [C3 review](../reviews/C3.md) and [C4 review](../reviews/C4.md), test algorithms | The test implementations include the boundary cases. | The robust table includes the extension of the constant wire and the empty share choice. The random probing evaluator caps a share request at the available count. These checks are evaluations. |
| [X4 review](../reviews/X4.md), gate minima | The width-two exclusions have kernel certificates. | `MaskingTest.RandomFreeB2AAlt.Minimum.binary_minimum` and `MaskingTest.RandomFreeB2AAlt.Minimum.basic_minimum` quantify over all budgets. The word-gate searches in B1 remain evaluations. |
| [X5 review](../reviews/X5.md), empty target fibre | The predicate explicitly excludes the empty experiment. | `UniformOnSharings` requires nonempty tapes, a surjective source decoder and an inhabited target fibre for every source secret. |

The dates and counts in [the integration record](../integration.md) refer to
the trees measured there. Section 10 gives the audit output for the source
identified at the start of this report.

## 14. How to reproduce the results

### 14.1 Commands

The commands run from the repository root with the pinned toolchain and dependencies.

| Command | Scope | Evidence |
| --- | --- | --- |
| `lake build Masking` | Library including Joined3 | Passed, 4,283 jobs |
| `lake build Masking MaskingTest audit` | Library, default tests and audit executable | Passed, 4,464 jobs |
| `lake exe audit` | Imported constants defined in the library | Passed, 10,989 examined, zero forbidden dependencies. The two listing modes gave the same output. |
| `lake build MaskingTest.Tools.FastCheck.Cross2` | Four kernel decisions with additive inputs | Passed, 4,285 jobs |
| `lake build MaskingTest.Slow2` | Separate group including the two kernel minimum proofs and the inventory | Round 3 used named builds for all B3 modules and the inventory. `lake env lean MaskingTest/Slow2.lean` checked the imports. The full separate group was not rebuilt. |

For a single declaration, the following file uses the same imports as the name
check. The command is `lake env lean <file>`.

```lean
import Masking
import MaskingTest
import MaskingTest.Explore.RandomFreeB2AAlt.Minimum
import Lean
open Masking

#check @bczB2A_isSNI
#print axioms bczB2A_isSNI
#check @MaskingTest.RandomFreeB2AAlt.Minimum.binary_minimum
#print axioms MaskingTest.RandomFreeB2AAlt.Minimum.binary_minimum
```

For the full check, a local Lean command iterated over the imported constants.
It selected public names with source ranges in modules rooted at `Masking` or
`MaskingTest`, excluded internal details and issued `#check` on each explicit
identifier. It issued `#print axioms` for each theorem in that selection.
The test imports use the compiled minimum module directly. They do not
import the separate group entry point.

| Defining modules | Declarations checked | Theorems with axiom output | Distinct theorems indexed |
| --- | ---: | ---: | ---: |
| Library | 4,368 | 2,562 | 512 |
| Imported tests | 616 | 75 | 20 |
| Total | 4,984 | 2,637 | 532 |

Every project declaration named in this report and the index passed the
name check. The check also covered the referenced Lean, Mathlib and CSLib
declarations separately. All 370 quoted theorem headers in Sections 2 to 9
match their source through the conclusion. The 549 index rows agree with
the defining files and the axiom output. Checking a name verifies that it
resolves. The statements in words and proof descriptions require reading
the source.

### 14.2 Main theorems, instances, and boundaries

Locations in the table are relative to `Masking/Gadgets/`. The index gives
the other files. Each instance applies the indicated kernel theorem.
The last column distinguishes the order, the width and the security notion.

| Theorem | Source | Instance | Boundary |
| --- | --- | --- | --- |
| `xorGadget_isPINI` | `Linear.lean:244` | Two shares, one bit, order two | PINI holds at all orders. `xorGadget_not_isSNI` excludes SNI at order one for positive share count and width. |
| `refreshMasks_isPINI` | `Linear.lean:583` | Three shares, one bit, order three | For three shares of positive width, SNI fails at order two. |
| `fullRefresh_isSNI` | `Linear.lean:1296` | Three shares, two bits, order two | With positive share count and width, order `n` fails by Appendix A. |
| `iswMul_isSNI` | `Mult.lean:1056` | Three shares, two bits, order two | With positive share count and width, order `n` fails. `iswMul_not_isPINI` excludes order-one PINI for `n ≥ 2` and positive width. |
| `domAnd_isSNI` | `Mult.lean:1248` | Two shares, one bit, order one | SNI fails at order two. PINI fails at order one. |
| `goubinB2A_isProbingSecure` | `Goubin.lean:423` | Two bits, order one | `goubinB2A_not_isNI` excludes order-one NI for `k ≥ 2`. |
| `goubinA2B_isProbingSecure` | `Goubin.lean:950` | Two bits, order one | `goubinA2B_not_isNI` excludes order-one NI for `k ≥ 2`. |
| `goubinA2B_size` | `Goubin.lean:914` | One bit, ten gates | The formula needs `1 ≤ k`. The evaluation at zero bits gives ten gates. |
| `goubinSNI_isSNI` | `Goubin.lean:1106` | Two bits, order one | At positive width SNI fails at order two. |
| `bczB2A_implements` | `HighOrderB2A.lean:1087` | Three shares, two bits | The correctness proof requires `1 ≤ n`. |
| `bczB2A_isSNI` | `HighOrderB2A.lean:1295` | Three shares, two bits, order two | For positive share count and width, order `n` fails. |

## Appendix A. Applications of the public results

### A.1 Multiplication followed by conversion

These expressions were checked in a local file with the imports in Section 14.
They apply existing kernel theorems. They introduce no new library declarations.

```lean
open Masking

section
variable (n k : ℕ) (hn : 1 ≤ n)

#check ((bczB2A_isSNI n k hn).comp (iswMul_isSNI n k) :
  IsSNI (((bczB2A n k).toGadget (wordInterp k)).comp
    ((iswMul n k).toGadget (wordInterp k))) (n - 1))

#check (((bczB2A_isSNI 3 2 (by decide)).comp (iswMul_isSNI 3 2)).isProbingSecure
  (xorEncoding_isPrivate 2 2) :
  IsProbingSecure (((bczB2A 3 2).toGadget (wordInterp 2)).comp
    ((iswMul 3 2).toGadget (wordInterp 2))) (xorEncoding 3 2) 2)

end
```

There is one intermediate sharing. The first application uses the product
of independent tapes. The second uses privacy of three XOR shares at
order two. The observation still ranges over wires in both stages.

### A.2 Fan-out and the largest SNI order

Feeding both inputs of the two-share AND from one sharing gives a
one-probe failure by `domAnd_fanOut`. NI would give probing security
because the input sharing is private. The local check uses this implication.

```lean
#check (fun h => domAnd_fanOut.2 (IsNI.isProbingSecure h (boolEncoding_isPrivate 1)) :
  ¬ IsNI ((domAnd.toGadget boolInterp).mapInputs fun _ => ()) 1)
```

For the SNI boundary, `IsSNI.lt_of_implements` takes a nonempty tape,
a correct implementation, a surjective input decoder and two secret
inputs giving different answers at one port. Observing all output shares
of that port would cost no internal probes. Simulation without input
shares would then force identical decoded results.

| Kernel premises | Two choices of secrets | Consequence |
| --- | --- | --- |
| `fullRefresh_implements`, `bczB2A_implements`, `xorEncoding_isSurjective` | Zero and one in a positive-width word | For `n ≥ 1` the largest SNI order is `n - 1`. |
| `iswMul_implements`, `xorEncoding_isSurjective` | Two zeros and two ones as the two pairs of positive-width inputs | The bitwise products differ. For `n ≥ 1` the largest SNI order is `n - 1`. |
| `goubinSNI_implements`, `xorEncoding_isSurjective` | Zero and one in a positive-width word | The largest SNI order is one. |
| `domAnd_implements` | Two false inputs and two true inputs | Any bit is the XOR of itself and false. The largest SNI order is one. |

The following application uses `n + 1` shares. The explicit inequality of
the two words holds at positive width.

```lean
section
variable (n k : ℕ)

#check (fun (h : IsSNI ((bczB2A (n + 1) k).toGadget (wordInterp k)) (n + 1))
    (hne : (1 : BitVec k) ≠ 0) =>
  (Nat.lt_irrefl (n + 1)) (h.lt_of_implements (bczB2A_implements (n + 1) k (Nat.succ_pos n))
    (xorEncoding_isSurjective n k) (s := fun _ => 1) (s' := fun _ => 0) (k := 0) hne))

end
```

The same output argument works with two actual input tuples witnessing
different decoded outputs, even when some other input secret has no
sharing. The [base scratch proof](../directions/D.md) used that premise.
The public theorem uses surjectivity.

### A.3 Evidence at small parameters

| Fact | Evidence |
| --- | --- |
| An empty sample space makes every cross-multiplied comparison true. A missing secret may therefore escape detection. | Definition of `SameDist` in Section 3 and the test proofs `MaskingTest.Review.X1.empty_middle` and `MaskingTest.Review.X1.missing_secret`. |
| Zero-width words give identical observations. | Kernel proof `MaskingTest.Review.X1.zero_width_sni`. |
| At width one subtraction is XOR. Complement at any width is subtraction from all ones. | Kernel proofs `MaskingTest.Review.X1.one_bit_sub` and `MaskingTest.Review.X1.complement_tag`. |
| The BCZ and Coron random word counts agree at two shares. The BCZ gate count with the outer constant and the random word charge is below the operation count from two shares on. | Kernel proofs `MaskingTest.Review.X1.conversion_base` and `MaskingTest.Review.X1.bcz_charged_lt`. |
| The builder may return a share after allocating a random identifier. An invalid returned wire can pass the local flag and fail final validation. | Kernel proofs `MaskingTest.Review.X1.counter_only` and `MaskingTest.Review.X1.output_check`. |
| Goubin A2B has ten gates at widths zero and one. The two-share one-bit refresh satisfies order-one SNI. | Compiled guards in `MaskingTest/Review/X1/Costs.lean` and `MaskingTest/Review/X1/Circuits.lean`. |
| The two-share one-bit XOR gadget satisfies order-three PINI and fails order-two probing security. | Evaluation recorded in [D](../directions/D.md). The general PINI theorem and the visible-input bound in Section 9.6 also explain the result. |

## References

The labels are those of the research notes. "Not read" means that the research notes say that the full text was not read.

- Y. Ishai, A. Sahai, D. Wagner. *Private Circuits: Securing Hardware against Probing Attacks*. CRYPTO 2003. Not read.
- L. Goubin. *A Sound Method for Switching between Boolean and Arithmetic Masking*. CHES 2001. Not read.
- M. Rivain, E. Prouff. *Provably Secure Higher-Order Masking of AES*. CHES 2010. The README names the paper. The research notes give no label.
- G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini. *Strong Non-Interference and Type-Directed Higher-Order Masking*. CCS 2016. The notes use the account in the thesis of Belaïd (V).
- H. Groß, S. Mangard, T. Korak. *Domain-Oriented Masking: Compact Masked Hardware Implementations with Arbitrary Protection Order*. TIS 2016. The README names the paper. The research notes give no label.
- J.-S. Coron. *High-Order Conversion From Boolean to Arithmetic Masking*. CHES 2017. Not read.
- L. Bettale, J.-S. Coron, R. Zeitoun. *Improved High-Order Conversion From Boolean to Arithmetic Masking*. TCHES 2018. Not read in the search of note 02. V for some definitions and lemmas in note 03, where V permits a thesis or a book chapter of an author (Section 11.4).
- G. Cassiers, F.-X. Standaert. *Trivially and Efficiently Composing Masked Gadgets With Probe Isolating Non-Interference*. IEEE TIFS 2020. V.
- G. Cassiers, F.-X. Standaert. TCHES 2021, issue 2. V. The notes do not give the title.
- S. Belaïd. PhD thesis, 2015. V.
- D. Goudarzi, T. Prest, M. Rivain, D. Vergnaud. TCHES 2021, issue 3. V. The notes do not give the title.
- S. Belaïd, F. Benhamouda, A. Passelègue, E. Prouff, A. Thillard, D. Vergnaud. Eurocrypt 2016. V through the thesis of Thillard. The notes do not give the title.
- P. Pauls. *Extending MASKVERIF to Advanced Masking Schemes*. Master's thesis, Universität zu Lübeck, 2023. V.

The conversions and the tools of Sections 9.3 and 11.3 have their references in research notes 01 and 02.
