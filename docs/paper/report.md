# A Lean 4 framework for masked circuits in the probing model

Technical report on the library `lean-circuit-masking`.

| Item | Value |
| --- | --- |
| Date | 2026-12-27 |
| State of the source | commit `48006ff`, no change to a Lean file |
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Dependencies | Mathlib `v4.37.1`, CSLib `v4.37.1` |
| Audit | 841 declarations examined, 0 with `sorry`, 0 with an axiom outside the policy |

How to read this report:

- All Lean names are in the namespace `Masking`. For example, `IsNI` is `Masking.IsNI`.
- The Lean code blocks are copies from the source. A copy of a theorem stops before its proof. A comment gives the file.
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
2. Probing security is not closed under composition. Thus stronger notions (NI, SNI, PINI) are necessary to build large circuits from small gadgets.

A conversion between Boolean masking and arithmetic masking adds a third difficulty.
The same wires carry XOR and addition modulo `2 ^ k`. These two operations are linear over different structures.

### 1.2 The contribution

The library gives these items:

- **One model for mixed circuits.** The same word-level circuit has XOR gates and addition gates.
- **Decidable definitions of the security notions.** They use counts of random values.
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

A program of CSLib is a dependent type: the wires of gate `j` have an index below `j`.
To write such a program directly needs a proof for each gate.
The builder in `Masking/Circuit/Builder.lean` removes these proofs from the definition of a circuit.

- A wire identifier is a natural number (`WireId := ℕ`). The circuit inputs come first and the gates follow.
- `BuildM σ inputCount` is a state monad. Its state has the program, the number of gates, the flag `ok`, and the number of random values.
- `emit` adds one gate. If an argument does not refer to an existing wire, `emit` does not add the gate and clears the flag `ok`.
- `freshRand` gives the identifier of the next random input.
- `Word.psi a b` adds the two gates of `(a ⊕ b) - b`.

Thus the builder is total, and the validity of a circuit is one Boolean check (`buildOk`).
Each gadget has a theorem which says that this check is `true`, for example `goubinB2A_buildOk`.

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
```

- The probes are the wires of the program: the shares, the random values, and the result of each gate.
- The wire type is an `Option`. The wire `none` has the constant value `default`. It is the result of a reference to a wire that does not exist. A probe on it gives no information.
- `MaskedCircuit.build` makes a circuit from a builder program with a standard layout. Share `j` of input `i` has the identifier `nI * i + j`. Random value `q` has the identifier `m * nI + q` for `m` input sharings.
- `MaskedCircuit.wellFormed_of_buildOk` proves that a program that passes the check gives a well-formed circuit.
- `MaskedCircuit.complete_build` proves that each share and each random value is a circuit input. Thus each share is a wire that the adversary can probe.

## 3. Counting semantics

The random values of a gadget are uniform on a finite type `R`.
Thus the probability of a value `v` is a number of random values divided by the size of `R`.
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
2. **The notions are decidable.** The library has `Decidable` instances for all notions. Thus Lean can evaluate a notion for a small gadget.
3. **Equal distributions give a bijection.** The theorem `SameDist.exists_equiv` is the most important tool of the security proofs:

```lean
-- Masking/Security/Simulatable.lean
theorem SameDist.exists_equiv {f g : R → Ω} (h : SameDist f g) :
    ∃ e : R ≃ R, ∀ r, g (e r) = f r

theorem sameDist_of_equiv {R' : Type*} [Fintype R'] {f : R → Ω} {g : R' → Ω}
    (e : R ≃ R') (h : ∀ r, g (e r) = f r) : SameDist f g
```

A limit of the definition: if one sample space is empty, `SameDist` is true for each pair of functions (checked in scratch).
Thus `SameDist.trans` has the hypothesis `[Nonempty R']` for the middle space.
This limit has no effect on the randomness of the circuits, because `Fin c.randCount → V` is not empty when `V` is not empty.
It has an effect on `IsProbingSecure` only for a secret that has no sharing.
The theorems `xorEncoding_isSurjective` and `addEncoding_isSurjective` prove that each secret has a sharing for `n + 1` shares.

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
The usual definition uses a simulator. The library proves that the two forms are equivalent:

```lean
-- Masking/Security/Simulatable.lean
theorem simulatable_iff_exists_simulator [Inhabited V] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔
      ∃ sim : ((i : ι) → S i → V) → R → Ω,
        ∀ x, SameDist (obs x) (sim fun i j => x i j.1)
```

The simulator puts the value `default` in the shares that it does not get. Then it runs the gadget.
The simulation is perfect: the two distributions are equal.
The quantification is over all share tuples, not only over the sharings of one secret.

### 4.3 Correctness and the four notions

All definitions are in `Masking/Security/Notions.lean`.
The section variables are `[Fintype R] [DecidableEq V] [DecidableEq W]`.

```lean
def Implements (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, encOut.decode (G.output x r k) = f (fun i => encIn.decode (x i)) k
```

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
- `t` can be larger than the number of shares. The share-wise gadgets are NI and PINI for each `t`.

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

### 5.3 Composition

The theorems are in `Masking/Security/Composition.lean`.
All of them are about the semantic operations on gadgets of Section 2.1.

**Sequential composition through one sharing.** The hypothesis `[Unique κ]` says that there is exactly one middle sharing.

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

**Fan-out with a refresh.** A two-input NI gadget gets `x` and an SNI refresh of `x`.

```lean
theorem IsNI.comp_refresh
    {G : Gadget (Unit ⊕ Unit) κ n nO V R₂ W₂} {Rf : Gadget Unit Unit n n V R₁ W₁} {t : ℕ}
    (hG : IsNI G t) (hRf : IsSNI Rf t) :
    IsNI ((G.comp ((Gadget.wiring Unit n V).par Rf)).mapInputs fun _ => ()) t
```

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

**Example.** The theorems apply to the gadgets of the library directly.
For each `n` and `k` with `1 ≤ n`, the conversion `bczB2A` after the multiplication `iswMul` is SNI for the order `n - 1` (checked in scratch).

**Not in the library:** a theorem for an arbitrary graph of gadgets, and a theorem that connects `Gadget.comp` with a composed program.

## 6. The gadgets

Each circuit is a function of the word size `k`, and of `n` where `n` is not fixed.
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

### 6.1 Share-wise gadgets

`xorGadget` computes `x_j ⊕ y_j` for each index `j`. `addGadget` computes `x_j + y_j`.

```lean
-- Masking/Gadgets/Linear.lean
theorem xorGadget_size (n k : ℕ) : (xorGadget n k).size = n
theorem xorGadget_implements (n k : ℕ) :
    Implements ((xorGadget n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 ^^^ s 1)
theorem xorGadget_isNI (n k t : ℕ) : IsNI ((xorGadget n k).toGadget (wordInterp k)) t
theorem xorGadget_isPINI (n k t : ℕ) : IsPINI ((xorGadget n k).toGadget (wordInterp k)) t
```

`addGadget_size`, `addGadget_implements`, `addGadget_isNI`, and `addGadget_isPINI` have the same form with `addEncoding n (BitVec k)` and `s 0 + s 1`.

### 6.2 RefreshMasks

The circuit uses `n - 1` random values. Each share but the last gets a new random value by XOR.
The last share collects all random values, one at a time.

```lean
-- Masking/Gadgets/Linear.lean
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

The last theorem says that `n - 1` output shares alone need no input share.
The gadget is not SNI, because an internal probe on the last share breaks this property (Section 7).

### 6.3 The full refresh

For each pair `i < j`, the circuit adds one new random value to share `i` and to share `j`.
This gadget is also known as the ISW refresh.

```lean
-- Masking/Gadgets/Linear.lean
theorem fullRefresh_size (n k : ℕ) : (fullRefresh n k).size = n * (n - 1)
theorem fullRefresh_implements (n k : ℕ) :
    Implements ((fullRefresh n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)
theorem fullRefresh_isSNI (n k : ℕ) :
    IsSNI ((fullRefresh n k).toGadget (wordInterp k)) (n - 1)
```

### 6.4 The ISW multiplication

The circuit computes the bitwise AND of two Boolean sharings.
For each pair `i < j`, it uses a new random value `r` and computes `((r ⊕ (a_i ∧ b_j)) ⊕ (a_j ∧ b_i))`. The parentheses are important for security.
Then output share `i` is `a_i ∧ b_i` plus all table entries of row `i`.

```lean
-- Masking/Gadgets/Mult.lean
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
The function is not affine in its first argument for three or more bits:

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

theorem goubinB2A_size (k : ℕ) : (goubinB2A k).size = 7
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
theorem goubinA2B_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).size = 5 * k + 5
theorem goubinA2B_implements (k : ℕ) :
    Implements ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s)
theorem goubinA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1
```

The library has no theorem about NI for this circuit.
For `k = 2`, the circuit is not NI for the order one (evaluated).

### 6.8 The SNI variant

The circuit `goubinSNI` first refreshes the two shares with one random word.
Then it applies the conversion of Goubin with a second random word. The source calls it the variant of Coron.

```lean
-- Masking/Gadgets/Goubin.lean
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
The conversion of Goubin is probing secure and not NI. A composition that needs NI cannot use it directly.

The hypotheses are necessary in these cases:

- For `k = 0` all words are equal. Then each gadget is SNI for each order (checked in scratch for `xorGadget n 0` and `refreshMasks 3 0`).
- For `k = 1`, `goubinB2A` is NI for the order one (evaluated).

## 8. Proof ideas

This section describes the proofs in the source files.
Names with the label (private) are private declarations. Read them in the source file.

### 8.1 The common pattern

To prove that an observation is simulatable, take two inputs `x` and `x'` that agree on `S`.
Then find a permutation of the random values that changes a run on `x` into a run on `x'` with the same probed values.
`sameDist_of_equiv` changes this permutation into an equality of distributions.
`SameDist.exists_equiv` gives the opposite direction. Thus a proof can take a permutation from a hypothesis.

### 8.2 NI gives probing security

File: `Masking/Security/Relations.lean`. The main lemma is `Simulatable.joint_sharing`.

1. Replace the observation with a simulator that gets the shares in `S` only.
2. `IsPrivate` says that the shares in `S i` have the same distribution for each secret, for each input `i`.
3. `sameDist_pi` combines the inputs, because their sharings are independent.
4. `SameDist.bind` adds the randomness of the simulator.

### 8.3 Composition

File: `Masking/Security/Composition.lean`. The main lemma is `Simulatable.comp_obs`.

1. Simulate `G₂` first. This gives a set `T` of middle shares.
2. Add the wires of the middle shares in `T` to the probes on `G₁`. Simulate `G₁` with the larger set.
3. Take a permutation of the first random source. For each value of the first source, take a permutation of the second source. Combine them with `Equiv.prodShear`.

The theorems differ only in the count of probes.
For NI, the middle shares count as probes on `G₁`. With one middle sharing, the total is at most `|P|`.
For an SNI gadget `G₁`, the middle shares are output probes. Thus they do not increase the number of input shares.
For PINI, the sets of share indices are the same for all middle sharings. Thus the number of middle sharings is not important.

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

**Correctness.** `ISW.run_pairs` and `ISW.run_rows` give the values of the table and of the rows.
`ISW.xorSum_matrix` is the algebraic core: the sum of a matrix with diagonal entries `a_i ∧ b_i` and with pair sums `(a_i ∧ b_j) ⊕ (a_j ∧ b_i)` is the product of the two secrets.

**Security.**

1. Each wire gets a tag (`ISW.Tag`): `row i`, `product i j`, or `masked i j mode`. The mode is `raw` for the random value, `partialSum` for the first XOR, or `full` for the second XOR. `ISW.trace_body` and `ISW.wire_tags` prove that each wire has a tag.
2. `ISW.demand` gives one share index of each input for each tag. Thus the simulation set of each input has at most as many elements as the set of tags.
3. `ISW.baseline_safe` gives a change of the masks that keeps all internal probes.
4. The output probes can still be different. The number of probes is less than `n`. Thus a free row exists. `ISW.coupling` uses the masks between the free row and the observed output rows to remove the differences.
5. `ISW.sni_of_tags` combines these steps.

### 8.11 The AND gadget with domain-oriented masking

File: `Masking/Gadgets/Mult.lean`. The proof uses `isSNI_one_of_wire` and examines each wire.
Each product uses one share of each input. Each wire after the XOR with `z` is uniform.
Probing security follows from `IsSNI.isProbingSecure` and `boolEncoding_isPrivate`.

### 8.12 The high-order conversion: correctness

File: `Masking/Gadgets/HighOrderB2A.lean`. `BCZ.run_cm` is an induction on `n`.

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

The steps of the induction (`BCZ.simulate`, with the private lemma `simulate_aux`):

1. Divide the internal probes into four sets: the local steps (refresh and `Φ`), the first child, the second child, and the merge step.
2. `BCZ.MergeTrace.select` moves the output probes and the merge probes to outputs of the two children. A probe on a sum needs one output of each child.
3. `BCZ.select_local` classifies each local probe. A probe on a refresh mask or on an intermediate value of the first share is a function of input share 1 and of all masks but one. Each other local probe is a function of `y₁` and of one more value `y_i`.
4. The two children give two requests by the induction hypothesis.
5. `BCZ.couple` finds one request for the parent and a permutation of the `n` refresh masks. The permutation satisfies the local probes and the two child requests.
6. `BCZ.simulation_step` combines this permutation with the permutations of the two children.
7. `secure_top` (private) transfers the result to the circuit. For `p + o ≤ n - 1`, the request is `some S` with at most `p` shares. A direct probe on an input share uses one share. The input share `n + 1` is the constant 0, thus the simulator knows it.

The research notes describe a lemma of the paper with a similar second case (research note 03, Section 7).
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

`Masking/Complexity/Asymptotics.lean` defines `IsBigOAtTop`, `IsThetaAtTop`, `IsPolyBounded`, `KIndependent`, and `KLinear`.
These definitions use the asymptotic notions of Mathlib. `isBigOAtTop_iff` gives an equivalent statement with natural numbers.
`not_isPolyBounded_two_pow` proves that `2 ^ n` has no polynomial bound.

`Masking/Complexity/Recurrence.lean` solves the recurrences that recursive gadgets have, for example `doubling_rec_unroll` and `doubling_rec_linear_from`.

### 9.3 The cost of the high-order conversion

File: `Masking/Gadgets/HighOrderB2A.lean`. The file defines four cost functions from the literature and one exact count.

| Function | Recurrence | Closed form (proved) |
| --- | --- | --- |
| `bczOps` | `T 1 = 1`, `T n = 2 * T (n - 1) + 6 * n + 1` | `bczOps_closed (n : ℕ) (hn : 1 ≤ n) : bczOps n + 6 * n + 13 = 10 * 2 ^ n` |
| `bczRand` | `R 1 = 0`, `R n = 2 * R (n - 1) + n` | `bczRand_closed (n : ℕ) (hn : 1 ≤ n) : bczRand n + n + 2 = 3 * 2 ^ (n - 1)` |
| `coronOps` | `T 2 = 11`, `T n = 2 * T (n - 1) + 12 * n - 3` | `coronOps_closed (n : ℕ) (hn : 2 ≤ n) : coronOps n + 12 * n + 21 = 14 * 2 ^ n` |
| `coronRand` | `R 2 = 2`, `R n = 2 * R (n - 1) + 3 * n - 2` | `coronRand_closed (n : ℕ) (hn : 2 ≤ n) : coronRand n + 3 * n + 4 = 3 * 2 ^ n` |
| `bczGates` | `G 1 = 1`, `G n = 2 * G (n - 1) + 5 * n - 2`, plus 1 if `n` is even | None. `two_pow_le_bczGates` and `bczGates_le_bczOps` are bounds. |

- `bczOps` and `bczRand` are the functions of the doc comments for the paper of Bettale, Coron, and Zeitoun. `coronOps` and `coronRand` are those for the paper of Coron. The research notes give the source of the operation formulas with the label S (search result only).
- `bczGates` is the exact number of gates of the program `bczCM`. `bczB2A_size` adds one constant gate.
- `coronOps` and `coronRand` are numbers only. The library has no circuit for the algorithm of Coron 2017.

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

`bczGates` is smaller than `bczOps`. One reason is that the papers count a random word as one operation (research note 02, label S).
With this convention, one level of the recursion costs `6 * n - 2` operations, plus 1 if `n` is even. The formula of the paper has `6 * n + 1`.
The library does not explain the remaining difference. This comparison is a derivation of this report.

### 9.4 Vocabulary for lower bounds

`Masking/Complexity/LowerBound.lean` defines `minCost` and the functions `probingComplexity`, `niComplexity`, and `sniComplexity`.
A value is the smallest cost of a well-formed circuit that is correct and secure. The values are in `ℕ∞`, because such a circuit possibly does not exist.
The theorems are general: for example `niComplexity_le_sniComplexity`, `probingComplexity_le_niComplexity`, and `sniComplexity_le`.
**The library has no lower bound for a concrete function.**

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

The decisions in `Security.lean` include: `domAnd` is SNI for 1 and not SNI for 2; `goubinB2A` is probing secure for `k = 2`; `goubinB2A` is NI for `k = 1` and not NI for `k = 2`; `bczB2A 2 2` is SNI for 1 and not SNI for 2.
The checks for 1 and 2 bits do not give a result for a larger `k`. The theorems do.

## 11. Related work

This section is a summary of the literature notes in [docs/research](../research/README.md). The date of the search is 2026-12-27.
The labels tell how an item was examined for those notes: **V** = the text was read, **A** = abstract only, **S** = search result only.
**No external source was opened for this report.**

### 11.1 Results of the search

- The search of this project found no earlier machine-checked proof, in any proof assistant, of the B2A conversion or the A2B conversion of Goubin.
- The search of this project found no earlier machine-checked proof of a high-order conversion between Boolean masking and arithmetic masking for each `n`.
- The search of this project found no earlier machine-checked lower bound for masking. This library has none either.

A search that finds nothing is not a proof that nothing exists.

### 11.2 Proof assistants

| Work | System | Contents | Relation to this library | Label |
| --- | --- | --- | --- | --- |
| cslib-frontier, masking directory (December 2026) | Lean 4 | Probing security, NI, SNI, PINI; ISW multiplication and refresh are SNI for each order over a finite ring or group; composition for fixed patterns; `PMF` traces | It has the ISW results, the relations, and the composition patterns. It has no conversion for masking and no gate-level circuit in this directory. | V |
| cslib-frontier, multi-party computation | Lean 4 | Share conversions between bit strings and `ZMod (2^k)` | The algebra is near. The threat model is the view of a party, not probes on wires. | V |
| FreeHold (2026) | Rocq | Gate-level model with glitches and transitions; DOM and HPC gadgets for each order; a compiler theorem for circuits over `GF(2)` | It has a stronger leakage model. It has no conversion. | V |
| Iskander, Kirah, 5 papers (2026) | Lean 4 | Arithmetic masking over `ZMod q` for the first order, with counting | No Boolean masking and no conversion. Their notion "PF-PINI" is not PINI. | V |
| Formalization of arXiv 2303.00580 (2026) | Lean 4 | Simulatability and PINI for Boolean gadgets | No conversion | V |
| ePrint 2026/2510 | Rocq, EasyCrypt | A compiler that keeps probing security, NI, SNI, and PINI | A different subject: compilation | S |
| Barthe et al., CCS 2016 | EasyCrypt | SNI of the multiplication and of the refresh for each order | The gadgets of Sections 6.3 and 6.4 | S; V through the thesis of Belaïd |
| Kura, Takashima, arXiv 2605.23316 | Logic on paper | NI and SNI proof rules; ISW is SNI for each order | Not machine-checked | V |

Thus the ISW multiplication, the SNI refresh, the relations between the notions, and composition for fixed patterns are not specific to this library.

### 11.3 Automated tools

Automated tools examine a fixed number of shares.
CheckMasks examined a high-order B2A conversion for `n ≤ 5` and uses the affine property of Goubin as a trusted rule (V).
Coco examined a second-order A2B conversion at 4 bits (V).
HOME accepted the high-order B2A of Bettale, Coron, and Zeitoun for the orders 1 to 4 (V).
The thesis of Pauls has a proof on paper that the B2A conversion of Goubin is probing secure and not NI (V).

### 11.4 Limits of the literature notes

- The ePrint archive, TCHES, Springer, ACM, and HAL refused automated access. Many items come from abstracts, search results, or later papers.
- Research note 02 says that the full texts of Goubin 2001, Coron 2017, and Bettale, Coron, Zeitoun 2018 were not read. Research note 03 gives the label V to some definitions and lemmas of Bettale, Coron, Zeitoun 2018. The two notes do not agree about this paper. Examine the primary paper before you cite a detail.
- Repositories in this area change quickly. Do the search again before a claim of priority.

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

8. The random values are uniform, independent, and of the same type as the data. The library has no model of a random number generator.
9. `Gadget.comp` works on gadgets, not on programs. No theorem connects it to one composed `MaskedCircuit`.
10. The composition theorems for NI and SNI are for one middle sharing. The library has no theorem for an arbitrary graph of gadgets. PINI permits more patterns through `comp`, `par`, `mapInputs`, and `comapOutputs`.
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
19. No theorem about depth or width of a concrete gadget, and no lower bound.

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
| 12 | `Goubin.lean`, doc of `goubinB2A_not_isNI`: no condition on `k`. | The theorem has `hk : 2 ≤ k`. For `k = 1` the circuit is NI for the order 1 (evaluated). |
| 13 | `Goubin.lean`, doc of `goubinB2A_xorNonlinearCount`: the two subtractions "are not affine over `GF(2)`". | The theorem counts operation names for each `k`. For `k = 1` a subtraction is a XOR (checked in scratch), thus it is affine. |

## 14. How to reproduce the results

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

## Appendix A. Statements that were checked in scratch

These statements are not in the library. The Lean kernel accepted them in a scratch file for this report.
Copy them into a file and run `lake env lean <file>`.

```lean
import Masking

open Masking Cslib.Circuits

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

-- Section 5.3. A composition of two gadgets of the library.
example (n k : ℕ) (hn : 1 ≤ n) : IsSNI (((bczB2A n k).toGadget (wordInterp k)).comp
    ((iswMul n k).toGadget (wordInterp k))) (n - 1) :=
  (bczB2A_isSNI n k hn).comp (iswMul_isSNI n k)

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

`#print axioms domAnd_fanout_not_isNI` gives `propext`, `Classical.choice`, and `Quot.sound`.

These lines are evaluations, not proofs. Each of the three decisions gives `false`:

```lean
import MaskingTest.Util

open Masking MaskingTest

#eval decide (IsNI ((domAnd.toGadget boolInterp).mapInputs (fun _ : Fin 2 => ())) 1)
#eval decide (IsProbingSecure ((domAnd.toGadget boolInterp).mapInputs (fun _ : Fin 2 => ()))
  (boolEncoding 2) 1)
#eval decide (IsNI (gadget 2 (goubinA2B 2)) 1)
#eval (goubinA2B 0).size  -- 10
```

## References

The labels are those of the research notes. "Not read" means that the research notes say that the full text was not read.

- Y. Ishai, A. Sahai, D. Wagner. *Private Circuits: Securing Hardware against Probing Attacks*. CRYPTO 2003. Not read.
- L. Goubin. *A Sound Method for Switching between Boolean and Arithmetic Masking*. CHES 2001. Not read.
- M. Rivain, E. Prouff. *Provably Secure Higher-Order Masking of AES*. CHES 2010. Named in the README file; the research notes give no label.
- G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini. *Strong Non-Interference and Type-Directed Higher-Order Masking*. CCS 2016. Not read; the contents were read in the thesis of Belaïd (V).
- H. Groß, S. Mangard, T. Korak. *Domain-Oriented Masking: Compact Masked Hardware Implementations with Arbitrary Protection Order*. TIS 2016. Named in the README file; the research notes give no label.
- J.-S. Coron. *High-Order Conversion From Boolean to Arithmetic Masking*. CHES 2017. Not read.
- L. Bettale, J.-S. Coron, R. Zeitoun. *Improved High-Order Conversion From Boolean to Arithmetic Masking*. TCHES 2018. The research notes do not agree (Section 11.4).
- G. Cassiers, F.-X. Standaert. *Trivially and Efficiently Composing Masked Gadgets With Probe Isolating Non-Interference*. IEEE TIFS 2020. V.
- S. Belaïd. PhD thesis, 2015. V.
