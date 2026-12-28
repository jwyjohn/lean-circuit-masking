# A Lean 4 framework for masked circuits in the probing model

Technical report on the library `lean-circuit-masking`.

| Item | Value |
| --- | --- |
| Date | 2026-12-27; corrected on 2026-12-28 after an independent review |
| State of the source | commit `48006ff`, no change to a Lean file |
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Dependencies | Mathlib `v4.37.1`, CSLib `v4.37.1` |
| Audit | 841 declarations examined, 0 with `sorry`, 0 with an axiom outside the policy |

How to read this report:

- The names of the library are in the namespace `Masking`. For example, `IsNI` is `Masking.IsNI`. Some names have one more part: `Gadget.obs` is `Masking.Gadget.obs`, `MaskedCircuit.toGadget` is `Masking.MaskedCircuit.toGadget`, and `BCZ.Request` is `Masking.BCZ.Request`. A code block has the short name of the source, for example `def obs`.
- The declarations in the Lean code blocks of Sections 2 to 9 are copies from the source. A copy of a theorem stops before its proof. A comment gives the file. The code in Section 14 and in Appendix A is new. Its names are not in the namespace `Masking`.
- **Proved** means that the Lean kernel checked the theorem in the library.
- **Evaluated** means that the Lean evaluator computed a result for fixed small parameters. An evaluation is not a proof.
- **Checked in scratch** means that the Lean kernel checked a statement in a file that is not in the library. Appendix A gives the code.
- `n` is the number of shares, `k` is the word size in bits, and `t` is the order.
- The file [theorems.md](theorems.md) is an index of the main theorems with their axioms.

## Abstract

Masking divides each secret value into random shares.
An adversary who reads a small number of wires must learn nothing about the secret.
This report describes a Lean 4 library for masked circuits in the probing model.
The library has a semantic model (gadgets) and a syntactic model (straight-line programs of CSLib).
It defines probing security, NI, SNI, and PINI with natural numbers only, without real numbers and without measure theory.
It proves the relations between the notions and composition theorems for fixed patterns.
It proves correctness, security, and exact gate counts for concrete circuits.
The circuits are: share-wise XOR and addition, two refresh gadgets, the ISW multiplication, a first-order AND gadget with domain-oriented masking, the conversions of Goubin, and the high-order Boolean to arithmetic conversion of Bettale, Coron, and Zeitoun.
The security theorem of the last conversion holds for each `n` with `1 ≤ n` and for each `k`.
The library also proves five negative results: each says that a gadget does not have a security notion.
Each theorem uses at most the axioms `propext`, `Classical.choice`, and `Quot.sound`.

## 1. Problem and contribution

### 1.1 The problem

A device that computes with a secret can leak the values on its wires.
Masking is a protection against this leakage.
It replaces a secret `s` with `n` shares.
In Boolean masking, `s` is the XOR of the shares.
In arithmetic masking, `s` is the sum of the shares modulo `2 ^ k`.
The circuit computes on the shares and uses new random values.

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
- **Gadgets as concrete programs.** Each gadget has a program, a proof that the program is well-formed, a correctness theorem, an exact gate count, and security theorems.
- **Conversions.** The library has the two conversions of Goubin for each word size, an SNI variant, and the high-order conversion of Bettale, Coron, and Zeitoun for each `n ≥ 1` and each `k`.
- **Negative results** for five gadgets.
- **Cost theorems** adjacent to the security theorems.
- **An audit program** that examines the axioms of the library.

Section 11 compares these items with other work.
The ISW multiplication, the relations between the notions, and composition for fixed patterns also have machine-checked proofs in other libraries.

### 1.3 Size of the library

| Directory | Contents | Lines |
| --- | --- | --- |
| `Masking/Foundations` | Counting, XOR-affine functions, borrow chains | 695 |
| `Masking/Circuit` | Gate bases, builder, masked circuits, execution rules | 1004 |
| `Masking/Security` | Gadgets, encodings, simulation, notions, relations, composition | 1306 |
| `Masking/Complexity` | Cost measures, asymptotics, recurrences, lower-bound vocabulary | 746 |
| `Masking/Gadgets` | The concrete gadgets and their proofs | 5416 |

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

All gadgets of the library use the word basis, with one exception: `domAnd` uses the bit basis.
No gadget of the library uses `modSignature`.

The functions `WordOp.IsXorAffine` and `WordOp.IsAddAffine` give a Boolean flag for each operation.
`IsXorAffine` is true for `const`, `not`, `shl`, `shr`, and `xor`.
`IsAddAffine` is true for `const`, `neg`, `shl`, `add`, and `sub`.
These flags are definitions. The library has no theorem that connects them to the semantic property `Masking.IsXorAffine` (see Section 13, item 13).

### 2.3 The builder

A program of CSLib is a dependent type: an argument of gate `j` is a circuit input or a gate before gate `j`.
To write such a program directly needs a proof for each gate.
The builder in `Masking/Circuit/Builder.lean` removes these proofs from the definition of a circuit.

- A wire identifier is a natural number (`WireId := ℕ`). The circuit inputs come first and the gates follow.
- `BuildM σ inputCount` is a state monad. Its state has the program, the number of gates, the flag `ok`, and the number of random values.
- `emit` adds one gate. If an argument does not refer to an existing wire, `emit` does not add the gate and clears the flag `ok`.
- `freshRand base` allocates the next random input. It returns the identifier `base + nextRand` and increases the counter `nextRand` by one. It adds no gate. In the standard layout with `m` input sharings of `nI` shares, the base must be `m * nI`, which is `randId m nI 0`.
- `Word.psi a b` adds the two gates of `(a ⊕ b) - b`.

Thus the builder is total, and the validity of a circuit is one Boolean check (`buildOk`).
The check has four conditions:

1. The flag `ok` is `true`.
2. The allocation counter `nextRand` is equal to the declared number `randCount`.
3. The program returns `o` lists, and each list has `nO` identifiers.
4. Each returned identifier refers to a wire.

Each gadget has a theorem which says that this check is `true`, for example `goubinB2A_buildOk`.

The check does not examine the source of a wire. With an incorrect base, `freshRand` can return the identifier of a share, and the check accepts the program (evaluated for `freshRand 0` with one share).
This is not a gap in the security theorems. They are about the circuit that the program makes.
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

- The probes are the wires of the program: the circuit inputs and the result of each gate.
- `WellFormed` says that each output share is a wire of the program. It says nothing about the inputs.
- `Complete` says that each share and each random value is a circuit input. Only for a complete circuit can the adversary probe each share and each random value.
- The wire type is an `Option`. The wire `none` has the constant value `default`. It is the result of a reference to a wire that does not exist. A probe on it gives no information.
- `MaskedCircuit.build` makes a circuit from a builder program with a standard layout. Share `j` of input `i` has the identifier `nI * i + j`. Random value `q` has the identifier `m * nI + q` for `m` input sharings.
- `MaskedCircuit.wellFormed_of_buildOk` proves that a program that passes the check gives a well-formed circuit.
- `MaskedCircuit.complete_build` proves that each circuit that `MaskedCircuit.build` makes is complete. All gadgets of the library use `MaskedCircuit.build`.

## 3. Counting semantics

The random values of a gadget are uniform on a finite type `R`.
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

- If one sample space is empty, `SameDist` is true for each pair of functions (checked in scratch). Thus `SameDist.trans` has the hypothesis `[Nonempty R']` for the middle space.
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
Its random value has the same type `R` as the random value of the gadget.
The simulation is perfect: the two distributions are equal.
The quantification is over all share tuples, not only over the sharings of one secret.
The published form of this equivalence is Lemma 2 of the thesis of Belaïd (research note 03, label V).

### 4.3 Correctness and the four notions

All definitions are in `Masking/Security/Notions.lean`.

```lean
def Implements (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, encOut.decode (G.output x r k) = f (fun i => encIn.decode (x i)) k
```

The definitions after `Implements` are in a section with the variables `[Fintype R] [DecidableEq V] [DecidableEq W]`. A definition has only the variables that it uses. `Implements` is before this section.

**Probing security.** The inputs are independent and uniform sharings of the secrets.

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

**Strong non-interference (SNI).** The probes on output shares do not count for the number of input shares.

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

- `IsNI` is the tight form. The bound is `|P|`, not `t`. Some papers use the name TNI for this form.
- In `IsSNI`, the bound is for each input. It is not a bound for all inputs together.
- `P` can contain an output wire. In `IsSNI` and `IsPINI`, such a probe counts as an internal probe.
- `IsPINI` needs the same number of shares for the inputs and for the outputs.
- `t` can be larger than the number of shares. The share-wise gadgets are NI and PINI for each `t`. This does not give probing security for each `t`, because the encoding must also be private for `t`. For example, `xorGadget 2 1` is PINI for the order 3 and not probing secure for the order 2 (evaluated).

Research note 03 (Section 9) gives a source with the same form for each definition: Cassiers and Standaert 2020, Definitions 3 to 5, for NI, SNI, and PINI; Cassiers and Standaert 2021, Definition 11, for probing security (label V).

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
Each row is a direct result of the named theorems. The library does not state the row as one theorem.

| Claim | Witness | Hypotheses |
| --- | --- | --- |
| NI does not give SNI | `refreshMasks_isNI`, `refreshMasks_three_not_isSNI` | `1 ≤ k` |
| PINI does not give SNI | `xorGadget_isPINI`, `xorGadget_not_isSNI` | `1 ≤ n`, `1 ≤ k` |
| SNI does not give PINI | `iswMul_isSNI`, `iswMul_not_isPINI`; also `domAnd_isSNI`, `domAnd_not_isPINI` | `2 ≤ n`, `1 ≤ k`; none for `domAnd` |
| NI does not give PINI | The row before, with `IsSNI.isNI` | As before |
| Probing security does not give NI | `goubinB2A_isProbingSecure`, `goubinB2A_not_isNI` | `2 ≤ k` |

The separation of SNI and PINI uses gadgets with two input sharings.
For gadgets with one input sharing and one output sharing, SNI gives PINI (Goudarzi, Prest, Rivain, and Vergnaud, Section 3.3; research note 03, label V).
cslib-frontier has this implication for gadgets with one input (research note 01, label V). This library does not have it.

### 5.3 Composition

The theorems are in `Masking/Security/Composition.lean`.
All of them are about the semantic operations on gadgets of Section 2.1.

**Sequential composition through one sharing.** The next four theorems have the hypothesis `[Unique κ]`. It says that there is exactly one middle sharing. The other composition theorems of the library do not have this hypothesis.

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
If `P₁.card + P₂.card ≤ t`, the simulation uses at most `P₁.card` shares of each input. The probes on the second gadget cost nothing.

**Fan-out with a refresh.** The gadget `G` has two input sharings. The first one is `x`, and the second one is the output of `Rf` on `x`.

```lean
theorem IsNI.comp_refresh
    {G : Gadget (Unit ⊕ Unit) κ n nO V R₂ W₂} {Rf : Gadget Unit Unit n n V R₁ W₁} {t : ℕ}
    (hG : IsNI G t) (hRf : IsSNI Rf t) :
    IsNI ((G.comp ((Gadget.wiring Unit n V).par Rf)).mapInputs fun _ => ()) t
```

The theorem needs SNI for `Rf` only, and it gives NI. It does not need that `Rf` keeps the secret.
The correctness of the composed gadget is a separate statement, and it needs `Implements` for `Rf`.
Two published or formal results are near. Lemma 4 of the thesis of Belaïd has two SNI gadgets and gives SNI (research note 03, label V). `fanoutWithRefresh_isTSNI` of cslib-frontier is a formal theorem for this wiring (research note 01, label V).

The source file says that the statement is false in general without the refresh.
The library has no theorem for this remark. This report has a counterexample.
The gadget `domAnd` is SNI for the order one. With one sharing at its two inputs, it is not NI for the order one (checked in scratch, Appendix A).
The witness is the wire of the product of `a₀` and `b₁`. After the fan-out it is `x₀ ∧ x₁`, and it needs two shares of one input.
This gadget is also not probing secure for the order one (evaluated).

**PINI.** PINI is closed under each composition of the library, with any finite number of middle sharings.

```lean
theorem IsPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h₂ : IsPINI G₂ t) (h₁ : IsPINI G₁ t) :
    IsPINI (G₂.comp G₁) t

theorem IsPINI.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ n n V R₁ W₁} {t : ℕ}
    (h : IsPINI G t) (f : ι → ι') : IsPINI (G.mapInputs f) t
```

`IsPINI.comapOutputs` gives the same result for a selection of the outputs.
`IsNI.par`, `IsSNI.par`, and `IsPINI.par` are the theorems for parallel composition.
Cassiers and Standaert 2020, Proposition 3, is the published statement for each composite gadget of PINI gadgets (research note 03, label V). The library has the patterns of this section only.

**Example.** The theorems apply to the gadgets of the library directly.
For each `n` and `k` with `1 ≤ n`, the conversion `bczB2A` after the multiplication `iswMul` is SNI for the order `n - 1` (checked in scratch).
With `n = 3` and `k = 2`, the composition is probing secure for the order 2 (checked in scratch). This step needs one more fact, the privacy of the encoding: `xorEncoding_isPrivate 2 2`. Appendix A has the two proofs.

**Not in the library:** a theorem for an arbitrary graph of gadgets, and a theorem that connects `Gadget.comp` with a composed program.

## 6. The gadgets

Each circuit except `domAnd` is a function of the word size `k`, and of `n` where `n` is not fixed.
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
| `goubinA2B k` | `Goubin.lean` | 2 | `5 * k + 5` for `1 ≤ k` | 1 | Probing security for 1 |
| `goubinSNI k` | `Goubin.lean` | 2 | 9 | 2 | SNI for 1 |
| `bczB2A n k` | `HighOrderB2A.lean` | each | `bczGates n + 1` | `bczRand n` | SNI for `n - 1`, with `1 ≤ n` |

For `n ≤ 1` the order `n - 1` is zero. Then the SNI statement is trivial, because `isSNI_zero` holds for each gadget.
For `1 ≤ n` and `1 ≤ k`, the order `n - 1` is the largest possible order for `fullRefresh`, `iswMul`, and `bczB2A`: these circuits are not SNI for the order `n` (checked in scratch, Appendix A).
The reason is general. The `n` output shares of a correct gadget determine the output secret.

Section 14.2 gives the location of each main theorem, one instance, and the nearest failing boundary.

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

The original gadget has registers that stop glitches. This model has no registers and no glitches.
Thus the theorems are about the standard probing model only.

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
For `r = 0` the function is the identity, thus it is affine for each `k` (checked in scratch).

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

The library has no theorem about NI for this circuit.
For `k = 2`, the circuit is not NI for the order one (evaluated). This is a result for `k = 2` only.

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
The private theorem `refreshMasks_not_isSNI_two` (`Linear.lean:719`) gives the same result for `n + 2` shares, for each `n`, for the order two and `1 ≤ k`.
The order is important: `refreshMasks 2 1` is SNI for the order one (evaluated).

The hypotheses about `k` are necessary in these cases:

- For `k = 0` all words are equal. Then each gadget is SNI for each order (checked in scratch for `xorGadget n 0` and `refreshMasks 3 0`).
- For `k = 0` and for `k = 1`, `goubinB2A` is NI for the order one (evaluated).

For comparison: the thesis of Pauls (2023) has a proof on paper that the B2A conversion of Goubin is probing secure and not NI (research note 01, label V).
The DeepMind formalization of arXiv 2303.00580 proves in Lean 4 that the masked XOR is PINI for each order, and that the DOM multiplication with two domains is not PINI (research note 01, label V). The results `xorGadget_isPINI` and `domAnd_not_isPINI` agree with it.
FreeHold proves that its DOM AND gadget is SNI and PINI for each order, in a gate-level model with registers and glitches (research note 01, label V for file headers and theorem statements). That gadget has other wires and other observations. This report did not examine the reason for the different result about PINI.

## 8. Proof ideas

This section describes the proofs in the source files.
Names with the label (private) are private declarations. Read them in the source file.

### 8.1 The common pattern

To prove that an observation is simulatable, take two inputs `x` and `x'` that agree on `S`.
Then find a permutation of the random values that changes a run on `x` into a run on `x'` with the same probed values.
`sameDist_of_equiv` changes this permutation into an equality of distributions.
`SameDist.exists_equiv` gives the opposite direction for two functions on one finite domain. Thus a proof can take a permutation from a hypothesis.

### 8.2 NI gives probing security

File: `Masking/Security/Relations.lean`. The main lemma is `Simulatable.joint_sharing`.
It has three hypotheses:

- `Simulatable obs S`;
- `enc.IsPrivate t`;
- `∀ i, (S i).card ≤ t`: for each input, the number of selected shares is at most `t`.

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

1. `goubinB2A_values` (private) gives a table of the values of all 10 wires: 3 inputs and 7 gates.
2. For a fixed secret, a uniform sharing and the random word are the same as a uniform pair `(r, γ)`. The bijection is `samples` (private).
3. `Safe` (private) says that the distribution of a wire is the same for each secret, when `(r, γ)` is uniform.
4. Each wire has a short proof of `Safe`. Either the wire depends on the masks only, or a uniform mask hides the secret, or the wire is the output `(x' ⊕ r) - r`, which is `s - r`.
5. `secure_of_safe` (private) gives the theorem through `isProbingSecure_one_of_wire`.

### 8.6 Correctness and security of the A2B conversion of Goubin

File: `Masking/Gadgets/Goubin.lean`.

**Correctness.** `goubinU A r i` is the carry recursion of `A + r` after `i` steps.
`add_eq_xor_goubinU` proves `A + r = A ⊕ r ⊕ goubinU A r m` for `k ≤ m + 1`.
The circuit does not compute this recursion directly. Its loop value is the carry word with a mask: `goubinU A r i ⊕ (γ <<< 1)`.
`goubinA2BLoop_eq` proves this loop invariant with bitwise identities.

**Security.** The loop has a length that depends on `k`. Thus a fixed table of wires is not sufficient.

1. `initialA2B_safe` (private) proves `Safe` for the first 12 wires: 3 inputs and 9 gates.
2. `loopA2B_run` (private) is an induction on the loop. Each step adds 5 gates, and each new wire is safe.
3. `triangular_bij` (private) is the important tool. Some wires have the form `γ ⊕ f (γ <<< 1)` with bitwise functions. Bit `i` has the mask `γ_i` and a term that depends on `γ_{i-1}` only. Such a map is a permutation, thus the wire is uniform.
4. `bodyA2B_run` (private) adds the final XOR gate. It combines the value `(γ <<< 1) ⊕ A` with the result of the loop. The two masks `γ <<< 1` cancel, and the value of the gate is `(A + r) ⊕ r`.
5. This last wire does not depend on `γ`. For a fixed secret `s = A + r` it is `s ⊕ r`, and `r` is uniform. `safe_output` (private) gives `Safe` for it.

### 8.7 Security of the SNI variant

File: `Masking/Gadgets/Goubin.lean`. The proof uses `isSNI_one_of_wire`.

After the initial refresh, the two shares are a uniform sharing.
`safe_refresh` (private) changes each `Safe` statement into a simulation from no input share.
Thus each of the 9 gate wires needs no input share. This includes the output wires.
A probe on an input share needs one share.

### 8.8 Share-wise gadgets and RefreshMasks

File: `Masking/Gadgets/Linear.lean`.

- Each wire depends on one share index only (`Depends`, private). `pini_of_gates` (private) gives PINI for each order, and `IsPINI.isNI` gives NI.
- For `refreshMasks`, the loop invariant `RefreshInv` (private) records the size, the random values, and the share index of each wire. The proof uses `BuildM.foldlM_inv`.
- For `refreshMasks_outputs_simulatable`, `refreshEquiv` (private) is a bijection between the masks and the sharings of the fixed secret. Thus the output is a uniform sharing. The theorem then uses `xorEncoding_isPrivate`.

### 8.9 The full refresh

File: `Masking/Gadgets/Linear.lean`, namespace `FullRefresh`.

1. `Chain` (private) is a trace of the loop. It has one step for each pair `(i, j)`, and `Chain.xor_eq` proves that each step keeps the XOR of the shares.
2. Let `p` be the number of internal probes and `o` the number of output probes, with `p + o ≤ n - 1`. Each internal probe blocks one position, and each output probe blocks one position. Thus one position is free.
3. The inputs `x` and `x'` can be different at the positions that no internal probe needs. The proof changes the masks of the pairs that touch the free position (`maskDiff`, private).
4. A position keeps its difference until its pair with the free position occurs (`pending`, private). Then the changed mask removes the difference.
5. `Chain.couple` (private) proves this by induction on the trace. `sni_of_labels` (private) counts the positions.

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

- `some S`: the simulator gets the input shares in `S`. If `p + o < n`, then `S` has at most `p` elements.
- `none`: the simulator gets the XOR of all input shares. This is permitted only for `p + o = n`.

`BCZ.simulate` is the result for one call of `bczCM`. It has these hypotheses:

- `1 ≤ n`, and the hypotheses of `BCZ.run_cm` about the inputs and the random inputs.
- The states `s` and `t` and the list `ds` are the states before and after the call and its result.
- Each internal probe is in `BCZ.Region`: it is a gate that the call added or a random input that the call allocated. Thus an input share is not an internal probe of the call.
- Each output probe is one of the returned identifiers `ds`.
- The number of probes is at most `n`.

The steps of the induction (the private lemma `simulate_aux`):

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
8. `secure_top` (private) transfers the result to the circuit. It uses only the case `p + o < n`, thus the request has at most `p` shares. This case gives SNI for the order `n - 1`. A direct probe on an input share is not in the region of the call. `secure_top` counts one share for it. The input share `n + 1` is the constant 0, thus the simulator knows it.

Research note 03 (Section 7, label V) records two statements of Bettale, Coron, and Zeitoun 2018 that are near:

- Lemma 7: the gadget `C_n` has `n + 1` input shares and `n` output shares. For fewer than `n` probes, at most `t_c` input shares are sufficient, where `t_c` is the number of internal probes. For exactly `n` probes, the XOR of all input shares is a second case. The type `BCZ.Request` has the same two cases.
- Theorem 2: the conversion is SNI for fewer than `n` probes. `bczB2A_isSNI` has the same form.

This report does not claim that the proof is the same as the proof in the paper.

### 8.14 The negative results

Each proof uses the same steps.

1. Give one probe set and assume that a set `S` of permitted size simulates it.
2. The size of `S` is too small. Thus one necessary share is not in `S`.
3. Give two inputs that agree on `S`.
4. `exists_rand_of_simulatable` (private) gives a random value for the second input with the same probed values.
5. The equations between the probed values have no solution. This is a contradiction.

## 9. Cost measures and cost theorems

### 9.1 General measures

File: `Masking/Complexity/Measures.lean`.

| Measure | Meaning | Main theorems |
| --- | --- | --- |
| `size` | The number of gates | — |
| `randCount` | The number of random values | — |
| `countOps` | The number of gates that satisfy a predicate | `countOps_le`, `countOps_add_countOps_not` |
| `weightedSize` | The sum of the gate costs | `weightedSize_one`, `weightedSize_indicator`, `weightedSize_mono` |
| `weightedDepth` | The largest cost of a path | `weightedDepth_le_weightedSize` |
| `width` | The largest number of live wires | `width_le`, `card_le_width`, `width_mono`, `liveCount_last` |
| `evalTimed` | Evaluation in the cost monad `TimeM` of CSLib | `evalTimed_ret`, `evalTimed_time` |

The theorem `evalTimed_time` proves that the time in the cost monad is `weightedSize`.

Three points about these measures:

- `xorNonlinearCount`, `addNonlinearCount`, and `andCount` count operation names with the flags of Section 2.2. They do not examine the function that a gate computes.
- In `width`, each circuit input is available from step 0. Random values are circuit inputs. Thus a random value that a gate uses late counts as live from the start.
- The library has no theorem about the depth or the width of a concrete gadget.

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
- `coronOps` and `coronRand` are numbers only. The library has no circuit for the algorithm of Coron 2017.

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
For comparison: research note 02 has conversions with a cost of the order `n ^ 2 * k` operations, thus polynomial in `n` and dependent on `k`: Coron, Großschädl, and Vadnala 2014, and `SecB2A_q` of Schneider, Paglialonga, Oder, and Güneysu 2019 (label V). Each paper has its own cost model, thus the numbers are not directly comparable. The library has no circuit for them.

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

`bczGates n ≤ bczOps n` holds for all `n`. The two numbers are equal for `n = 0` and `n = 1` (checked in scratch). The inequality is strict in the displayed rows, from 2 to 8.
The functions are about the program `bczCM`. The circuit `bczB2A n k` has one more gate, for the constant 0. For `n = 1` the circuit has 2 gates, and `bczOps 1 = 1`.

One reason for the difference is that the papers count a random word as one operation (research note 02, label S).
With this convention, one recursive step of `bczCM` with `n ≥ 2` costs `6 * n - 2` operations, plus 1 if `n` is even. The recurrence of `bczOps` has `6 * n + 1`.
The library does not explain the remaining difference. This comparison for each step is a derivation of this report (label D). It was examined by hand only.

### 9.4 Vocabulary for lower bounds

`Masking/Complexity/LowerBound.lean` defines `minCost` and the functions `probingComplexity`, `niComplexity`, and `sniComplexity`.
A value is the smallest cost of a well-formed circuit that is correct and secure. The values are in `ℕ∞`, because such a circuit possibly does not exist.
The minimum is over all circuits with `WellFormed`, correctness, and the notion. It does not need `Complete`. Thus a circuit in which a share or a random value is not a circuit input is also permitted.
The theorems are general: for example `niComplexity_le_sniComplexity`, `probingComplexity_le_niComplexity`, and `sniComplexity_le`. The last one says that the cost of one well-formed and correct SNI circuit is an upper bound.
**The library has no lower bound on the smallest cost of a concrete function.** `two_pow_le_bczGates` is a different statement: it is a lower bound on the gate count of one construction.

## 10. Trust

### 10.1 The policy

A theorem in the library `Masking` can use the axioms `propext`, `Classical.choice`, and `Quot.sound` only.
These are the usual axioms of Lean and Mathlib.
The library does not use `sorry`, `native_decide`, `bv_decide`, a new `axiom`, `unsafe`, `implemented_by`, or `extern`. A text search of `Masking/` and `MaskingTest/` found none of them.

A reader must trust the Lean kernel and the three axioms.
A reader must also read the definitions of Sections 2 to 4 and the circuit definitions of Section 6.
The kernel does not check that a definition has the intended meaning, or that a circuit is the published algorithm.
It is not necessary to trust the proofs, the builder lemmas, or the research notes.

### 10.2 The audit

The program `Audit.lean` loads the compiled library and collects the axioms of each declaration.
Its output for this checkout:

```text
declarations examined: 841
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

- The 841 declarations are 505 theorems and 336 definitions.
- The audit does not list private declarations. The library has 570 of them. The axioms of a private declaration are included when a listed theorem uses it.
- For this report, a scratch file examined all 1724 theorems, definitions, and opaque constants of the library, including private and generated ones. None uses an axiom outside the policy.
- 393 public theorems have a source position. Their axiom sets are: 360 with all three axioms, 6 with `propext` and `Quot.sound`, 7 with `propext` and `Classical.choice`, 3 with `propext` only, and 17 with no axiom.

The file [theorems.md](theorems.md) gives the axioms of 228 main theorems from `#print axioms`.

### 10.3 Checks by evaluation

The library `MaskingTest` has checks with `#guard`. The Lean evaluator runs them.
**These checks are not proofs.** No theorem uses them. Their purpose is to find an incorrect statement or an incorrect circuit.

| File | Contents | Run for this report |
| --- | --- | --- |
| `MaskingTest/Circuits.lean` | Validity, gate counts, recurrences, and input-output behaviour with pseudo-random inputs | Yes, passed |
| `MaskingTest/Security.lean` | Exhaustive decisions of the notions for very small gadgets | Yes, passed |
| `MaskingTest/Slow.lean` | The same for `refreshMasks`, `fullRefresh`, and `iswMul` with small parameters | **No.** The target `MaskingTest` does not import this file. |

A decision is a result for one gadget with fixed parameters. The next table gives the theorem that extends each decision of `Security.lean` about a security notion, if the library has one.

| Decision (evaluated) | Theorem for more parameters |
| --- | --- |
| `domAnd` is SNI and probing secure for the order 1, and not PINI for the order 1 | `domAnd_isSNI`, `domAnd_isProbingSecure`, `domAnd_not_isPINI`. They prove the same facts. `domAnd` has no parameter. |
| `domAnd` is not SNI for the order 2 | None in the library. Appendix A has a proof. |
| `goubinB2A 2` is probing secure for the order 1 | `goubinB2A_isProbingSecure`, for each `k` |
| `goubinB2A 1` is NI for the order 1 | None. This is specific to small `k`. |
| `goubinB2A 2` is not NI for the order 1 | `goubinB2A_not_isNI`, for `2 ≤ k` |
| `goubinA2B 2` is probing secure for the order 1 | `goubinA2B_isProbingSecure`, for each `k` |
| `goubinSNI 2` is SNI for the order 1 | `goubinSNI_isSNI`, for each `k` |
| `xorGadget 2 1` is NI and PINI for the order 2 | `xorGadget_isNI`, `xorGadget_isPINI`, for each `n`, `k`, `t` |
| `xorGadget 2 1` is not SNI for the order 1 | `xorGadget_not_isSNI`, for `1 ≤ n` and `1 ≤ k` |
| `bczB2A 2 2` is SNI for the order 1 | `bczB2A_isSNI`, for the order `n - 1` with `1 ≤ n` |
| `bczB2A 2 2` is not SNI for the order 2 | None in the library. Appendix A has a proof for the order `n`, with `1 ≤ n` and `1 ≤ k`. |

The decision of this report that `goubinA2B 2` is not NI for the order 1 has no theorem for another `k`.
In `MaskingTest/Slow.lean`, the checks that `refreshMasks 2 2` and `refreshMasks 3 1` are SNI for the order 1 have no theorem in the library.

## 11. Related work

This section is a summary of the literature notes in [docs/research](../research/README.md). The date of the search is 2026-12-27.
The labels tell how an item was examined for those notes: **V** = the text was read, **A** = abstract only, **S** = search result only, **D** = a derivation of the project.
In note 03, V also includes the text of a thesis or a book chapter of an author that contains the paper.
**No external source was opened for this report.** The search did not build the developments that it read (research note 01).

### 11.1 Results of the search

- The search of this project found no earlier machine-checked proof, in any proof assistant, of the B2A conversion or the A2B conversion of Goubin.
- The search of this project found no earlier machine-checked proof of a high-order conversion between Boolean masking and arithmetic masking for each `n`.
- The search of this project found no earlier machine-checked lower bound for masking, for example on the randomness or on the smallest number of gates of a function. This library has none either. Its lower bound `two_pow_le_bczGates` is about one construction.

A search that finds nothing is not a proof that nothing exists.

### 11.2 Proof assistants

| Work | System | Contents | Relation to this library | Label |
| --- | --- | --- | --- | --- |
| cslib-frontier, masking directory (December 2026) | Lean 4 | Probing security, NI, SNI, PINI; the ISW multiplication is SNI for each order over each finite commutative ring; the ISW refresh is SNI for each order over each finite additive group; composition for fixed patterns; `PMF` traces | It has the ISW results, the relations, and the composition patterns. It has no conversion for masking and no gate-level circuit in this directory. | V |
| cslib-frontier, multi-party computation | Lean 4 | Share conversions between bit strings and `ZMod (2^k)` | The algebra is near. The threat model is the view of a party, not probes on wires. | V for the file headers only |
| FreeHold (2026) | Rocq | Gate-level model with glitches and transitions; DOM and HPC gadgets for each order; a compiler theorem for circuits over `GF(2)` | It has a stronger leakage model. It has no conversion. | V for the file headers and the theorem statements |
| Iskander, Kirah, 5 papers (2026) | Lean 4 | Arithmetic masking over `ZMod q` for the first order, with counting | No Boolean masking and no conversion. Their notion "PF-PINI" is not PINI. | V |
| DeepMind formalization of Zaccaria, arXiv 2303.00580 (2026) | Lean 4 | Simulatability and PINI for Boolean gadgets: the masked XOR is PINI for each order; the DOM multiplication with 2 domains is not PINI | The same two facts as `xorGadget_isPINI` and `domAnd_not_isPINI`, in a different model. No conversion. | V |
| ePrint 2026/2510 | Rocq, EasyCrypt | A compiler that keeps probing security, NI, SNI, and PINI | A different subject: compilation | S |
| Barthe et al., Eurocrypt 2015 | A tool on EasyCrypt | Probing security for fixed orders | No result for each order | V through a later paper |
| Barthe et al., CCS 2016 | EasyCrypt | SNI of the multiplication and of the refresh for each order | The gadgets of Sections 6.3 and 6.4 | S; V through the thesis of Belaïd. The search did not find the proof scripts. |
| Kura, Takashima, arXiv 2605.23316 | Logic on paper | NI and SNI proof rules; ISW is SNI for each order | Not machine-checked | V |

Thus the ISW multiplication, the SNI refresh, the relations between the notions, and composition for fixed patterns are not specific to this library.

### 11.3 Automated tools

Automated tools examine a fixed number of shares.

- **CheckMasks** (Coron 2018) examined SNI of a high-order B2A conversion for 2 to 5 shares. It uses the affine property of Goubin as a trusted rule (research note 01, V). Research note 02 does not confirm the largest `n`, because the README file of the tool does not give it.
- **Coco** (Gigerl, Primas, and Mangard 2023) examined the B2A conversion of Goubin at 16 bits and a second-order A2B conversion at 4 bits, on netlists (research note 01, V).
- **HOME** (Gao et al.) accepted the high-order B2A of Bettale, Coron, and Zeitoun for the orders 1 to 4. It examined probing security only, not NI or SNI (research note 02, V).
- **maskVerif** with the rules of Pauls (2023) covers the first-order B2A of Goubin and of Coron. The thesis has a proof on paper that the B2A conversion of Goubin is probing secure and not NI (research note 01, V).

`bczB2A_isSNI` is a theorem for each `n ≥ 1` and each `k`. It proves SNI in the model of Section 2. It does not replace a tool that examines a netlist with glitches.

### 11.4 Limits of the literature notes

- The ePrint archive, TCHES, Springer, ACM, and HAL refused automated access. Many items come from abstracts, search results, or later papers.
- The notes have different searches. Research note 02 says that its search did not read the full texts of Goubin 2001, Coron 2017, and Bettale, Coron, Zeitoun 2018. Research note 03 gives the label V to some definitions and lemmas of Bettale, Coron, Zeitoun 2018. In note 03, V permits a thesis or a book chapter of an author. The two statements can both be correct. Examine the primary paper before you cite a detail.
- Repositories in this area change quickly. Do the search again before a claim of priority.

### 11.5 The nearest results for each part

This table gives, for each part of the library, the nearest published or formal results of the research notes.

| Part of the library | Nearest results | Note and label |
| --- | --- | --- |
| `simulatable_iff_exists_simulator` | Belaïd, thesis, Definition 11 and Lemma 2 | 03, V |
| Definitions of NI, SNI, PINI | Cassiers, Standaert 2020, Definitions 3 to 5 | 03, V |
| Definition of probing security | Cassiers, Standaert 2021, Definition 11 | 03, V |
| `refreshMasks_isNI`, `refreshMasks_three_not_isSNI` | Belaïd, thesis, Section 4.3.1: `RefreshMasks` is NI, and it is not SNI for `t ≥ 2` | 03, V |
| `IsNI.comp_refresh` | Belaïd, thesis, Lemma 4: SNI from two SNI gadgets. `fanoutWithRefresh_isTSNI` in cslib-frontier | 03, V; 01, V |
| Composition of NI and SNI | Cassiers, Standaert 2020, Proposition 1, for a general graph. The library has fixed patterns only. | 03, V |
| PINI | Cassiers, Standaert 2020, Propositions 2 to 5 | 03, V |
| `fullRefresh_isSNI`, `iswMul_isSNI` | Barthe et al. 2016 in EasyCrypt; cslib-frontier in Lean 4 | 01, S and V |
| Conversions of Goubin | Pauls 2023, on paper; Coco and HOME for fixed parameters | 01 and 02, V |
| `bczB2A_isSNI` | Bettale, Coron, Zeitoun 2018, Lemma 7 and Theorem 2, on paper; CheckMasks for 2 to 5 shares | 03, V; 01, V |
| `minCost` and the complexity functions | Belaïd et al. 2016: at least `d` random bits for `d ≥ 2` and at least `d + 1` for `d ≥ 3`, for multiplication over `GF(2)` in a compression model only. The library has definitions and general theorems, and no bound of this type. | 04, V through the thesis of Thillard |

## 12. Limits of the model

**Leakage**

1. No glitches. A probe gives the final value of one wire.
2. No transitions and no coupling between wires.
3. No registers and no clock. The model cannot express a register that stops a glitch.
4. The probes are not adaptive. The adversary selects the set `P` before the run.
5. No random probing model and no noisy leakage.
6. Perfect simulation only. The library has no statistical distance and no computational security.
7. Probes are at the word level. One probe gives a word of `k` bits. A word gate is atomic. The carries inside an addition gate are not wires. Thus a theorem about a word circuit is not a theorem about a bit-level adder.

**Randomness and composition**

8. In a masked circuit, the random values are uniform, independent, and of the same type as the data. A general gadget has one uniform value of an arbitrary finite type. If this type is empty, the security statements have no content (Section 3). The library has no model of a random number generator.
9. `Gadget.comp` works on gadgets, not on programs. No theorem connects it to one composed `MaskedCircuit`.
10. The sequential composition theorems for NI and SNI are for one middle sharing. `IsNI.comp_refresh` is for one pattern with two middle sharings. The library has no theorem for an arbitrary graph of gadgets. PINI permits more patterns through `comp`, `par`, `mapInputs`, and `comapOutputs`.
11. `IsPINI` needs equal numbers of input shares and output shares.
12. The library does not have MIMO-SNI, O-PINI, `(t, f)`-NI, IOS, or the intersection lemma for simulation sets.

**Gadgets**

13. The conversions of Goubin are for two shares and the order one only.
14. The library has no A2B conversion for a high order.
15. The high-order B2A conversion has an exponential cost in `n`.
16. No gadget uses the basis `ZMod q`.
17. The theorems are about circuits in Lean. They say nothing about a program that a compiler makes or about a hardware netlist.

**Cost**

18. Each word gate has the cost one in `size`. Random values are not in `size`.
19. No theorem about depth or width of a concrete gadget, and no lower bound on the smallest cost of a function.

**Evaluation**

20. The decision procedures are exhaustive. They are usable for very small gadgets only.

## 13. Differences between the texts and the Lean statements

This section lists places where a doc comment, the README file, or a note does not agree fully with a Lean statement.
The Lean statement is correct in each case. No file was changed.

| # | Text | Lean statement or fact |
| --- | --- | --- |
| 1 | `Goubin.lean`, module doc and doc of `goubinA2B_size`: the cost is `5 * k + 5` gates. | The theorem has `hk : 1 ≤ k`. For `k = 0` the size is 10, not 5 (evaluated). |
| 2 | README, section "Status": the results hold "for each number of shares `n` and each word size `k`". The conversions of Goubin are in this list. | The conversions of Goubin have two shares. `goubinSNI_isSNI` is for the order 1. `bczB2A_implements` and `bczB2A_isSNI` have `hn : 1 ≤ n`. |
| 3 | README, list of negative results: no hypotheses for the XOR gadget, for `RefreshMasks`, and for the ISW multiplication. | `xorGadget_not_isSNI` has `1 ≤ n` and `1 ≤ k`. `refreshMasks_three_not_isSNI` has `1 ≤ k`. `iswMul_not_isPINI` has `2 ≤ n` and `1 ≤ k`. For `k = 0` the first two claims are false (checked in scratch). |
| 4 | README: the composition theorems without conditions. | `IsNI.comp` and `IsSNI.comp` have `[Unique κ]`: exactly one middle sharing. |
| 5 | `HighOrderB2A.lean`, doc of `bczRand_le_coronRand`: "a smaller number of random values". | The statement is `≤` for `2 ≤ n`. For `n = 2` the two numbers are equal to 2 (checked in scratch). |
| 6 | `Linear.lean`, module doc: `RefreshMasks` "is not SNI for three or more shares". | The public theorem is for three shares. The private lemma `refreshMasks_not_isSNI_two` covers `n + 2` shares for the order two. |
| 7 | README: each theorem statement about a concrete gadget agrees with a check by evaluation. | The tests have no check for `addGadget_isNI`, `addGadget_isPINI`, and `refreshMasks_outputs_simulatable`. The security checks for `refreshMasks`, `fullRefresh`, and `iswMul` are only in `MaskingTest/Slow.lean`. |
| 8 | `Composition.lean`: without the refresh, the statement of `IsNI.comp_refresh` is false in general. | True, but the library has no theorem for it. Appendix A has a counterexample. |
| 9 | README: `simulatable_iff_exists_simulator` gives the equivalence. | The theorem has `[Inhabited V]`. |
| 10 | Research note 01, Section 9: the framework has cost theorems for depth and width. | The theorems about depth and width are general. No theorem is about a concrete gadget. |
| 11 | `docs/proofs/REPORT.md`, first part: 5 declarations with `sorry`. | This is the state of an earlier pass. The part "Second pass" and the audit give 0. |
| 12 | `Goubin.lean`, doc of `goubinB2A_not_isNI`: no condition on `k`. | The theorem has `hk : 2 ≤ k`. For `k = 0` and `k = 1` the circuit is NI for the order 1 (evaluated). |
| 13 | `Goubin.lean`, doc of `goubinB2A_xorNonlinearCount`: the two subtractions "are not affine over `GF(2)`". | The theorem counts operation names for each `k`. For `k = 1` a subtraction is a XOR (checked in scratch), thus it is affine. |
| 14 | `Goubin.lean:126`, doc of `not_isXorAffine_goubinPhi_left`: for three or more bits, `Φ` "is not XOR-affine in its first argument". | The theorem says that some `r` makes `x ↦ goubinPhi x r` nonaffine. For `r = 0` this function is affine (checked in scratch). |
| 15 | `README.md:125`: "A reference to a wire that does not exist clears the flag `ok`." | Only the operations that examine a reference clear the flag: `emit`, `emitL`, and `getWire`. A program with one input and no gate that returns `[[1]]` keeps `ok = true`, and `buildOk` is `false` (evaluated). |
| 16 | `Masked.lean:164`, doc of `buildOk`: "the program uses exactly `randCount` random values". | The check compares the allocation counter `nextRand` with `randCount`. It does not examine if a gate uses an allocated value. |
| 17 | `Linear.lean:254`, doc of `xorGadget_not_isSNI`: no hypotheses. | The theorem has `1 ≤ n` and `1 ≤ k`. |
| 18 | `Linear.lean:727`, doc of `refreshMasks_three_not_isSNI`: no hypothesis. | The theorem has `1 ≤ k`. |
| 19 | `Mult.lean:1153`, doc of `iswMul_not_isPINI`: no hypotheses. | The theorem has `2 ≤ n` and `1 ≤ k`. |
| 20 | `MaskingTest/Security.lean:39`: `goubinB2A` is NI "for one bit only". | It is NI for the order 1 for `k = 0` also (evaluated). |
| 21 | `Linear.lean:590`, doc of `refreshMasks_outputs_simulatable`: "these output shares are uniform and independent". | The conclusion says that their distribution does not depend on the input shares. The uniform sharing comes from the private bijection `refreshEquiv`, for `n + 1` shares. |
| 22 | `HighOrderB2A.lean:126`, doc of `bczOps_le_coronOps`: "a smaller number of operations". | The statement is `≤` for `3 ≤ n`. |
| 23 | `HighOrderB2A.lean:1040`, doc of `bczGates_le_bczOps`: "The gate count of this library". | The statement is about the inner program `bczCM`. The circuit `bczB2A` has one more gate. For `n = 1` it has 2 gates, and `bczOps 1 = 1`. |
| 24 | `Mult.lean:1033`, doc of `iswMul_xorNonlinearCount`: "`n ^ 2` AND gates". | The theorem counts the gates without the flag `IsXorAffine`. These gates are AND gates, because the program has only `Word.and` and `Word.xor` gates. No theorem says this. |
| 25 | `Measures.lean:284` and `289`, docs of `xorNonlinearCount` and `addNonlinearCount`: gates "that are not affine". | The definitions count the operations without the flag `IsXorAffine` or `IsAddAffine`. For example, `IsAddAffine` is `false` for the complement, but `not_eq_allOnes_sub` proves that the complement is a subtraction from a constant. |
| 26 | Research note 05, lines 20 to 22: the size of the A2B conversion "for each word size `k`", and the results for the high-order B2A "for each `n`". | `goubinA2B_size` has `1 ≤ k`. `bczB2A_implements` and `bczB2A_isSNI` have `1 ≤ n`. |

## 14. How to reproduce the results

### 14.1 Commands

Install elan. Run each command in the root directory of the repository.

| Command | Purpose | Result for this report |
| --- | --- | --- |
| `lake exe cache get` | Download the compiled files of Mathlib | Not run. The checkout was already built. |
| `lake build Masking MaskingTest audit` | Check all proofs and run the fast checks | Passed |
| `lake exe audit` | Examine the axioms | The library obeys the trust policy |
| `lake exe audit --list` | Print each declaration that does not obey the policy | Not run |
| `lake build MaskingTest.Slow` | Run the slow checks (approximately 10 minutes) | Not run |

The command `lake build` without arguments builds the library `Masking` only.

To examine one theorem, write a file with these lines and run `lake env lean <file>`:

```lean
import Masking
open Masking
#check @bczB2A_isSNI
#print axioms bczB2A_isSNI
```

### 14.2 Main theorems, instances, and boundaries

All names are in the namespace `Masking`. The locations are for the commit `48006ff`.
The instance satisfies all hypotheses of the theorem. The last column is the nearest case that this report knows to be false or not covered.

| Theorem | Location in `Masking/Gadgets` | Instance | Nearest boundary |
| --- | --- | --- | --- |
| `xorGadget_isPINI` | `Linear.lean:237` | `n = 2`, `k = 1`, `t = 2` | No boundary for PINI. SNI is false for the order 1 with `1 ≤ n`, `1 ≤ k` (`xorGadget_not_isSNI`). |
| `refreshMasks_isPINI` | `Linear.lean:574` | `n = 3`, `k = 1`, `t = 3` | No boundary for PINI. SNI is false for 3 shares, the order 2, and `1 ≤ k` (`refreshMasks_three_not_isSNI`). |
| `fullRefresh_isSNI` | `Linear.lean:1287` | `n = 3`, `k = 2`: the order 2 | SNI is false for the order `n` with `1 ≤ n`, `1 ≤ k` (Appendix A). |
| `iswMul_isSNI` | `Mult.lean:1050` | `n = 3`, `k = 2`: the order 2 | As the row before. PINI is false for the order 1 with `2 ≤ n`, `1 ≤ k` (`iswMul_not_isPINI`). |
| `domAnd_isSNI` | `Mult.lean:1240` | No parameter | SNI is false for the order 2 (Appendix A). PINI is false for the order 1 (`domAnd_not_isPINI`). |
| `goubinB2A_isProbingSecure` | `Goubin.lean:417` | `k = 2` | NI is false for the order 1 with `2 ≤ k` (`goubinB2A_not_isNI`). |
| `goubinA2B_isProbingSecure` | `Goubin.lean:944` | `k = 2` | NI is false for the order 1 and `k = 2` (evaluated). |
| `goubinA2B_size` | `Goubin.lean:908` | `k = 1`: 10 gates | For `k = 0` the size is 10, not 5 (evaluated). |
| `goubinSNI_isSNI` | `Goubin.lean:1100` | `k = 2` | SNI is false for the order 2 with `1 ≤ k` (Appendix A). |
| `bczB2A_implements` | `HighOrderB2A.lean:1077` | `n = 3`, `k = 2` | `n = 0` is not covered. |
| `bczB2A_isSNI` | `HighOrderB2A.lean:1285` | `n = 3`, `k = 2`: the order 2 | SNI is false for the order `n` with `1 ≤ n`, `1 ≤ k` (Appendix A). |

## Appendix A. Statements that were checked in scratch

These statements are not in the library. The Lean kernel accepted them in a scratch file for this report.
The names `isSNI_of_subsingleton`, `subsingleton_word_zero`, `not_isSNI_of_implements`, `one_ne_zero_of_pos`, `fan`, and `domAnd_fanout_not_isNI` are at the root, not in the namespace `Masking`.
Copy the code into a file and run `lake env lean <file>`.

```lean
import Masking

open Masking Cslib.Circuits

-- Section 6.6 and Section 13, item 14. For `r = 0`, the function is affine.
example (k : ℕ) : IsXorAffine (fun x : BitVec k => goubinPhi x 0) := by
  simpa only [goubinPhi_zero_right] using (isXorLinear_id (k := k)).isXorAffine

-- Section 9.3. The two counts are equal for 0 and for 1.
example : bczGates 0 = bczOps 0 ∧ bczGates 1 = bczOps 1 := by decide

-- Section 13, item 5.
example : bczRand 2 = coronRand 2 := by decide

-- Section 13, item 13. For one bit, the subtraction is the XOR.
example : ∀ a b : BitVec 1, a - b = a ^^^ b := by decide

-- Section 3. An empty sample space makes `SameDist` true for each pair.
example {R' Ω : Type} [Fintype R'] [DecidableEq Ω] (f : Empty → Ω) (g : R' → Ω) :
    SameDist f g := by
  intro v; simp [count]

-- Section 7. If all values are equal, each gadget is SNI for each order.
theorem isSNI_of_subsingleton {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R] [DecidableEq V]
    [DecidableEq W] [Subsingleton V] (G : Gadget ι κ nI nO V R W) (t : ℕ) : IsSNI G t := by
  intro P O _
  refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, ?_⟩
  intro x x' _
  have h : G.obs (P ∪ G.outWires O) x = G.obs (P ∪ G.outWires O) x' := by
    funext r w
    exact Subsingleton.elim _ _
  rw [h]

theorem subsingleton_word_zero : Subsingleton (BitVec 0) := ⟨fun a b => by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; have := b.isLt; omega⟩

example (n t : ℕ) : IsSNI ((xorGadget n 0).toGadget (wordInterp 0)) t :=
  haveI := subsingleton_word_zero; isSNI_of_subsingleton _ t
example (t : ℕ) : IsSNI ((refreshMasks 3 0).toGadget (wordInterp 0)) t :=
  haveI := subsingleton_word_zero; isSNI_of_subsingleton _ t

-- Section 6. The `nO` output shares of a correct gadget determine the output secret.
-- Thus the gadget is not SNI for the order `nO`, if the output secret is not constant.
theorem not_isSNI_of_implements {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R] [Nonempty R]
    [DecidableEq V] [DecidableEq W] {G : Gadget ι κ nI nO V R W} {encIn : Encoding nI V}
    {encOut : Encoding nO V} {f : (ι → V) → κ → V} (h : Implements G encIn encOut f) (k : κ)
    {x x' : ι → Fin nI → V}
    (hf : f (fun i => encIn.decode (x i)) k ≠ f (fun i => encIn.decode (x' i)) k) :
    ¬ IsSNI G nO := by
  intro hs
  let O : Finset (κ × Fin nO) := Finset.univ.map (Function.Embedding.sectR k (Fin nO))
  have hsim := hs.simulatable_outputs O (by simp [O])
  obtain ⟨e, he⟩ := (hsim x x' (by intro i j hj; simp at hj)).exists_equiv
  obtain ⟨r⟩ := ‹Nonempty R›
  have hout : G.output x' (e r) k = G.output x r k := by
    funext j
    have hj : (k, j) ∈ O := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    exact congrFun (he r) ⟨G.out k j, Finset.mem_image.mpr ⟨(k, j), hj, rfl⟩⟩
  exact hf (by rw [← h x r k, ← h x' (e r) k, hout])

theorem one_ne_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : (1 : BitVec k) ≠ 0 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

example (n k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((fullRefresh (n + 1) k).toGadget (wordInterp k)) (n + 1) := by
  obtain ⟨a, ha⟩ := xorEncoding_isSurjective n k 1
  obtain ⟨b, hb⟩ := xorEncoding_isSurjective n k 0
  refine not_isSNI_of_implements (fullRefresh_implements (n + 1) k) 0
    (x := fun _ => a) (x' := fun _ => b) ?_
  simpa [ha, hb] using one_ne_zero_of_pos hk

example (n k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((iswMul (n + 1) k).toGadget (wordInterp k)) (n + 1) := by
  obtain ⟨a, ha⟩ := xorEncoding_isSurjective n k 1
  obtain ⟨b, hb⟩ := xorEncoding_isSurjective n k 0
  refine not_isSNI_of_implements (iswMul_implements (n + 1) k) 0
    (x := fun _ => a) (x' := fun _ => b) ?_
  simpa [ha, hb] using one_ne_zero_of_pos hk

example (n k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((bczB2A (n + 1) k).toGadget (wordInterp k)) (n + 1) := by
  obtain ⟨a, ha⟩ := xorEncoding_isSurjective n k 1
  obtain ⟨b, hb⟩ := xorEncoding_isSurjective n k 0
  refine not_isSNI_of_implements (bczB2A_implements (n + 1) k (by omega)) 0
    (x := fun _ => a) (x' := fun _ => b) ?_
  simpa [ha, hb] using one_ne_zero_of_pos hk

example (k : ℕ) (hk : 1 ≤ k) : ¬ IsSNI ((goubinSNI k).toGadget (wordInterp k)) 2 := by
  obtain ⟨a, ha⟩ := xorEncoding_isSurjective 1 k 1
  obtain ⟨b, hb⟩ := xorEncoding_isSurjective 1 k 0
  refine not_isSNI_of_implements (goubinSNI_implements k) 0
    (x := fun _ => a) (x' := fun _ => b) ?_
  simpa [ha, hb] using one_ne_zero_of_pos hk

example : ¬ IsSNI (domAnd.toGadget boolInterp) 2 :=
  not_isSNI_of_implements domAnd_implements 0
    (x := fun _ j => decide (j = 0)) (x' := fun _ _ => false) (by decide)

-- Section 5.3. A composition of two gadgets of the library.
example (n k : ℕ) (hn : 1 ≤ n) : IsSNI (((bczB2A n k).toGadget (wordInterp k)).comp
    ((iswMul n k).toGadget (wordInterp k))) (n - 1) :=
  (bczB2A_isSNI n k hn).comp (iswMul_isSNI n k)

-- Section 5.3. From SNI to probing security, for 3 shares, 2 bits, and the order 2.
-- The composition is semantic (`Gadget.comp`). It has two input words.
-- The last argument is the privacy of the input encoding.
example : IsProbingSecure (((bczB2A 3 2).toGadget (wordInterp 2)).comp
    ((iswMul 3 2).toGadget (wordInterp 2))) (xorEncoding 3 2) 2 :=
  ((bczB2A_isSNI 3 2 (by decide)).comp (iswMul_isSNI 3 2)).isProbingSecure
    (xorEncoding_isPrivate 2 2)

-- Section 5.3. Fan-out without a refresh does not keep NI.
abbrev fan := (domAnd.toGadget boolInterp).mapInputs (fun _ : Fin 2 => ())

theorem domAnd_fanout_not_isNI : ¬ IsNI fan 1 := by
  intro h
  let w : Option (Wire domAnd.inputCount domAnd.size) := some (.gate (1 : Fin 8))
  have hw (x : Unit → Fin 2 → Bool) (r) : fan.wire w x r = (x () 0 && x () 1) := rfl
  obtain ⟨S, hS, hs⟩ := h {w} (by simp)
  have hc : (S ()).card ≤ 1 := by simpa using hS ()
  have key (j : Fin 2) (hj : j ∉ S ()) : False := by
    let x : Unit → Fin 2 → Bool := fun _ _ => true
    let y : Unit → Fin 2 → Bool := fun _ i => decide (i ≠ j)
    have hxy : AgreeOn S x y := by
      intro _ i hi
      have : i ≠ j := fun e => hj (e ▸ hi)
      simp [x, y, this]
    obtain ⟨e, he⟩ := (hs x y hxy).exists_equiv
    have h1 := congrFun (he fun _ => false) ⟨w, by simp⟩
    simp only [Gadget.obs_apply, hw] at h1
    revert h1
    fin_cases j <;> simp [x, y]
  by_cases h0 : (0 : Fin 2) ∈ S ()
  · refine key 1 fun h1 => ?_
    exact absurd (Finset.card_le_one.mp hc 0 h0 1 h1) (by decide)
  · exact key 0 h0
```

`#print axioms` gives `propext`, `Classical.choice`, and `Quot.sound` for `domAnd_fanout_not_isNI` and for `not_isSNI_of_implements`.

These lines are evaluations, not proofs. Each `#guard` is an assertion: Lean gives an error if the value is not `true`.

```lean
import MaskingTest.Util

open Masking MaskingTest Cslib.Circuits

-- Section 5.3. The fan-out without a refresh.
#guard !decide (IsNI ((domAnd.toGadget boolInterp).mapInputs (fun _ : Fin 2 => ())) 1)
#guard !decide (IsProbingSecure ((domAnd.toGadget boolInterp).mapInputs (fun _ : Fin 2 => ()))
  (boolEncoding 2) 1)

-- Section 6.7 and Section 13, item 1.
#guard !decide (IsNI (gadget 2 (goubinA2B 2)) 1)
#guard (goubinA2B 0).size == 10

-- Section 4.3. PINI for a large order does not give probing security without privacy.
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 3)
#guard !decide (IsProbingSecure (gadget 1 (xorGadget 2 1)) (xorEncoding 2 1) 2)

-- Section 7. Two instances outside the hypotheses of the negative results.
#guard decide (IsSNI (gadget 1 (refreshMasks 2 1)) 1)
#guard decide (IsNI (gadget 0 (goubinB2A 0)) 1)

-- Section 9.3. The inequality is strict from 2 to 8.
#guard (List.range 7).all fun i => bczGates (i + 2) < bczOps (i + 2)

-- Section 2.3. With an incorrect base, the check accepts a share as a random value.
def shareAsRandom : BuildM boolSignature (1 * 1 + 1) (List (List WireId)) := do
  let a ← freshRand 0
  pure [[a]]
#guard MaskedCircuit.buildOk 1 1 1 1 1 shareAsRandom

-- Section 13, item 15. An output that does not exist does not clear the flag `ok`.
def missingOutput : BuildM boolSignature (1 * 1 + 0) (List (List WireId)) := pure [[1]]
#guard missingOutput.run'.2.ok
#guard !MaskedCircuit.buildOk 1 1 1 1 0 missingOutput
```

## References

The labels are those of the research notes. "Not read" means that the research notes say that the full text was not read.

- Y. Ishai, A. Sahai, D. Wagner. *Private Circuits: Securing Hardware against Probing Attacks*. CRYPTO 2003. Not read.
- L. Goubin. *A Sound Method for Switching between Boolean and Arithmetic Masking*. CHES 2001. Not read.
- M. Rivain, E. Prouff. *Provably Secure Higher-Order Masking of AES*. CHES 2010. Named in the README file; the research notes give no label.
- G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini. *Strong Non-Interference and Type-Directed Higher-Order Masking*. CCS 2016. Not read; the contents were read in the thesis of Belaïd (V).
- H. Groß, S. Mangard, T. Korak. *Domain-Oriented Masking: Compact Masked Hardware Implementations with Arbitrary Protection Order*. TIS 2016. Named in the README file; the research notes give no label.
- J.-S. Coron. *High-Order Conversion From Boolean to Arithmetic Masking*. CHES 2017. Not read.
- L. Bettale, J.-S. Coron, R. Zeitoun. *Improved High-Order Conversion From Boolean to Arithmetic Masking*. TCHES 2018. Not read in the search of note 02. V for some definitions and lemmas in note 03, where V permits a thesis or a book chapter of an author (Section 11.4).
- G. Cassiers, F.-X. Standaert. *Trivially and Efficiently Composing Masked Gadgets With Probe Isolating Non-Interference*. IEEE TIFS 2020. V.
- G. Cassiers, F.-X. Standaert. TCHES 2021, issue 2. V. The notes do not give the title.
- S. Belaïd. PhD thesis, 2015. V.
- D. Goudarzi, T. Prest, M. Rivain, D. Vergnaud. TCHES 2021, issue 3. V. The notes do not give the title.
- S. Belaïd, F. Benhamouda, A. Passelègue, E. Prouff, A. Thillard, D. Vergnaud. Eurocrypt 2016. V through the thesis of Thillard. The notes do not give the title.
- P. Pauls. *Extending MASKVERIF to Advanced Masking Schemes*. Master's thesis, Universität zu Lübeck, 2023. V.

The conversions and the tools of Sections 9.3 and 11.3 have their references in research notes 01 and 02.
