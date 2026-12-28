/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.Security
public import Masking.Security.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random probing composability

A gadget is `(t, p, ε)`-*random probing composable* (RPC) if, for each selection of at most `t`
shares of each output, the values on the leaking wires and on these output shares are
simulatable from at most `t` shares of each input, except with a probability of at most `ε`.

A composition of RPC gadgets is an RPC gadget, and the values of `ε` add up. This is the union
bound: the simulation of the composition fails only if the simulation of one gadget fails.
The gadgets have different wires, thus their leakage events are independent. The output shares
that the first gadget must simulate depend on the leaking wires of the second gadget only.

## Main definitions

* `Masking.IsRPC G L t p ε`: `(t, p, ε)`-random probing composability for the leaking wires `L`.
* `Masking.Gadget.rewire`: the gadget that permutes, renames, or removes sharings.
* `Masking.GadgetCircuit`: a circuit of gadgets: base gadgets, `rewire`, sequential composition,
  and parallel composition.

## Main statements

The statements about probabilities have the condition `0 ≤ p ≤ 1`.

* `Masking.IsRPC.isRandomProbingSecure`: `(t, p, ε)`-RPC and an encoding for which `t` shares do
  not depend on the secret (`Encoding.IsPrivate`) give random probing security.
* `Masking.IsRPC.comp`, `Masking.IsRPC.par`: sequential and parallel composition.
* `Masking.GadgetCircuit.isRandomProbingSecure`: a circuit with `m` base gadgets that are
  `(t, p, ε)`-RPC is `(p, m * ε)`-random probing secure, for an encoding with
  `Encoding.IsPrivate t`. The leaking wires are the disjoint union of the sets of leaking wires of
  the base gadgets.
* `Masking.IsSNI.isRPC`: a `t'`-strongly non-interfering gadget with `m` outputs is
  `(t, p, ε)`-RPC for `(1 + m) * t ≤ t'`.

## Implementation notes

The definition of the literature has a deterministic simulator that selects the input shares for
each set of leaking wires. The probability in the definition is minimal for the best selection.
Thus this file uses the sets for which no selection of at most `t` shares is sufficient.

The notion does not use an encoding. Thus the composition theorems also hold for a circuit that
contains conversion gadgets.

In a composition of the literature, the output wires of a gadget do not leak, because they are
the input wires of the next gadget. In this file, the set `L` gives the convention.

## References

* S. Belaïd, J.-S. Coron, E. Prouff, M. Rivain, A. R. Taleb, *Random Probing Security:
  Verification, Composition, Expansion and New Constructions*, CRYPTO 2020, Definition 6,
  Theorem 1, Proposition 1.
-/

@[expose] public section

namespace Masking

open Finset

/-! ### The notion -/

section Definition

variable {ι κ V R W K : Type*} {nI nO : ℕ}

/-- The pairs of an output and a share index that the family `J` selects. -/
def outPairs [Fintype κ] [DecidableEq κ] (J : κ → Finset (Fin nO)) : Finset (κ × Fin nO) :=
  univ.biUnion fun k => (J k).image (Prod.mk k)

/-- A pair is in `outPairs J` exactly if its share index is in the set of its output. -/
theorem mem_outPairs [Fintype κ] [DecidableEq κ] {J : κ → Finset (Fin nO)} {q : κ × Fin nO} :
    q ∈ outPairs J ↔ q.2 ∈ J q.1 := by
  obtain ⟨k, j⟩ := q
  simp [outPairs]

/-- At most `t` shares of each output give at most `|κ| * t` pairs. -/
theorem card_outPairs_le [Fintype κ] [DecidableEq κ] {J : κ → Finset (Fin nO)} {t : ℕ}
    (hJ : ∀ k, (J k).card ≤ t) : (outPairs J).card ≤ Fintype.card κ * t := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul univ _ t fun k _ => card_image_le.trans (hJ k)).trans ?_
  simp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V]
variable [Fintype R] [DecidableEq W]

/-- The simulation of the leaking wires `P` and of the output shares `J` needs more than `t`
shares of an input. -/
def IsRPCFailure (G : Gadget ι κ nI nO V R W) (t : ℕ) (J : κ → Finset (Fin nO))
    (P : Finset W) : Prop :=
  IsThresholdFailure G t (P ∪ G.outWires (outPairs J))

/-- A finite check decides if a set is a failure set of composability. -/
instance IsRPCFailure.decidable (G : Gadget ι κ nI nO V R W) (t : ℕ)
    (J : κ → Finset (Fin nO)) : DecidablePred (IsRPCFailure G t J) := fun P => by
  unfold IsRPCFailure
  infer_instance

/-- `(t, p, ε)`-random probing composability for the leaking wires `L`. -/
def IsRPC [CommRing K] [LE K] (G : Gadget ι κ nI nO V R W) (L : Finset W) (t : ℕ) (p ε : K) :
    Prop :=
  ∀ J : κ → Finset (Fin nO), (∀ k, (J k).card ≤ t) →
    failureFn (IsRPCFailure G t J) L p ≤ ε

/-- A finite check decides composability for concrete values of `p` and `ε`. -/
instance IsRPC.decidable [CommRing K] [LE K] [DecidableLE K] (G : Gadget ι κ nI nO V R W)
    (L : Finset W) (t : ℕ) (p ε : K) : Decidable (IsRPC G L t p ε) := by
  unfold IsRPC
  infer_instance

omit [Fintype ι] [DecidableEq ι] [Fintype V] in
/-- A superset of a failure set is a failure set. -/
theorem IsRPCFailure.mono {G : Gadget ι κ nI nO V R W} {t : ℕ} {J : κ → Finset (Fin nO)}
    {P Q : Finset W} (h : IsRPCFailure G t J P) (hPQ : P ⊆ Q) : IsRPCFailure G t J Q :=
  IsThresholdFailure.mono h (union_subset_union_left hPQ)

omit [Fintype ι] [DecidableEq ι] [Fintype V] in
/-- Without output shares, the failure sets are the failure sets for the threshold `t`. -/
theorem isRPCFailure_empty (G : Gadget ι κ nI nO V R W) (t : ℕ) (P : Finset W) :
    IsRPCFailure G t (fun _ => ∅) P ↔ IsThresholdFailure G t P := by
  have h : outPairs (fun _ : κ => (∅ : Finset (Fin nO))) = ∅ :=
    eq_empty_of_forall_notMem fun q hq => notMem_empty q.2 (mem_outPairs.mp hq)
  rw [IsRPCFailure, h, Gadget.outWires, image_empty, union_empty]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : Gadget ι κ nI nO V R W} {L : Finset W} {t : ℕ} {p ε : K}

/-- The bound `ε` of composability is not negative. -/
theorem IsRPC.nonneg (h : IsRPC G L t p ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : 0 ≤ ε :=
  (failureFn_nonneg h₀ h₁).trans (h (fun _ => ∅) (by simp))

omit [IsStrictOrderedRing K] in
/-- A larger `ε` is a weaker statement. -/
theorem IsRPC.mono {ε' : K} (h : IsRPC G L t p ε) (hε : ε ≤ ε') : IsRPC G L t p ε' :=
  fun J hJ => (h J hJ).trans hε

/-- Composability for a leakage probability gives composability for each smaller leakage
probability. -/
theorem IsRPC.mono_prob {q : K} (h : IsRPC G L t q ε) (h₀ : 0 ≤ p) (hpq : p ≤ q)
    (h₁ : q ≤ 1) : IsRPC G L t p ε :=
  fun J hJ => (failureFn_mono_prob h₀ hpq h₁ fun _ _ hPQ hP => hP.mono hPQ).trans (h J hJ)

/-- Random probing composability and a private encoding give random probing security. -/
theorem IsRPC.isRandomProbingSecure (h : IsRPC G L t p ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {enc : Encoding nI V} (henc : enc.IsPrivate t) : IsRandomProbingSecure G enc L p ε := by
  refine (failureFn_mono h₀ h₁ fun P _ hP => ?_).trans (h (fun _ => ∅) (by simp))
  exact (isRPCFailure_empty G t P).mpr (hP.isThresholdFailure henc)

omit [IsStrictOrderedRing K] in
/-- If one selection of output shares is not simulatable from `t` shares of each input without a
leaking wire, the gadget is RPC only for `ε ≥ 1`. -/
theorem IsRPC.one_le_of_failure (h : IsRPC G L t p ε) {J : κ → Finset (Fin nO)}
    (hJ : ∀ k, (J k).card ≤ t) (hf : IsRPCFailure G t J ∅) : 1 ≤ ε :=
  (failureFn_eq_one fun P _ => hf.mono (empty_subset P)).symm.le.trans (h J hJ)

/-- A `t'`-strongly non-interfering gadget is `(t, p, ε)`-RPC when `m ≤ t` leaking wires and `t`
shares of each output are at most `t'` probes. The value `ε` is the probability that more than
`m` wires leak. With `m < t` the theorem also applies when `t'` is too small for `m = t`. -/
theorem IsSNI.isRPC_of_le {m t' : ℕ} (h : IsSNI G t') (hm : m ≤ t)
    (ht : m + Fintype.card κ * t ≤ t') (L : Finset W) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRPC G L t p
      (∑ i ∈ Ioc m L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i)) := by
  intro J hJ
  refine failureFn_le_choose h₀ h₁ fun P _ hP hf => ?_
  obtain ⟨S, hS, hs⟩ := h P (outPairs J) ((Nat.add_le_add hP (card_outPairs_le hJ)).trans ht)
  exact hf S (fun i => ((hS i).trans hP).trans hm) hs

/-- A `t'`-strongly non-interfering gadget is `(t, p, ε)`-RPC when `t` leaking wires and `t`
shares of each output are at most `t'` probes. The value `ε` is the probability that more than
`t` wires leak. The condition is `(1 + |κ|) * t ≤ t'` for `|κ|` outputs. For one output it is
`2 * t ≤ t'`: with the SNI order `t' = n - 1`, this is Proposition 1 of Belaïd et al. (2020). The
condition for more than one output is a derivation of this project. -/
theorem IsSNI.isRPC {t' : ℕ} (h : IsSNI G t') (ht : t + Fintype.card κ * t ≤ t')
    (L : Finset W) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRPC G L t p
      (∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i)) :=
  h.isRPC_of_le le_rfl ht L h₀ h₁

end Definition

/-! ### Composition -/

section Compose

variable {ι κ μ V K : Type*} {nI nM nO : ℕ}
variable [Fintype V] [DecidableEq V] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

omit [Fintype V] [DecidableEq V] in
private theorem out_mem_of_mem [Fintype κ] [DecidableEq κ] {R W : Type*} [DecidableEq W]
    (G : Gadget ι κ nI nO V R W) {J : κ → Finset (Fin nO)} {k : κ} {j : Fin nO} (hj : j ∈ J k) :
    G.out k j ∈ G.outWires (outPairs J) :=
  mem_image.mpr ⟨(k, j), mem_outPairs.mpr hj, rfl⟩

/-- **Sequential composition.** The values of `ε` of the two gadgets add up. The outputs of the
first gadget are the inputs of the second gadget, for each number of sharings. -/
theorem IsRPC.comp [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] {R₁ R₂ W₁ W₂ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq W₁]
    [DecidableEq W₂] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {L₁ : Finset W₁} {L₂ : Finset W₂} {t : ℕ} {ε₁ ε₂ : K} (h₂ : IsRPC G₂ L₂ t p ε₂)
    (h₁ : IsRPC G₁ L₁ t p ε₁) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsRPC (G₂.comp G₁) (L₁.disjSum L₂) t p (ε₁ + ε₂) := by
  classical
  intro J hJ
  -- The shares of the middle sharings that the second gadget needs.
  have sel (P₂ : Finset W₂) : ∃ T : κ → Finset (Fin nM), (∀ k, (T k).card ≤ t) ∧
      (¬ IsRPCFailure G₂ t J P₂ → Simulatable (G₂.obs (P₂ ∪ G₂.outWires (outPairs J))) T) := by
    by_cases h : IsRPCFailure G₂ t J P₂
    · exact ⟨fun _ => ∅, by simp, fun hn => absurd h hn⟩
    · simp only [IsRPCFailure, IsThresholdFailure, not_forall, not_not] at h
      obtain ⟨T, hT, hs⟩ := h
      exact ⟨T, hT, fun _ => hs⟩
  choose T hT hs using sel
  refine failureFn_disjSum_le (fun P₂ => IsRPCFailure G₁ t (T P₂)) hp₀ hp₁
    (h₁.nonneg hp₀ hp₁) ?_ (fun P₂ _ _ => h₁ (T P₂) (hT P₂)) (h₂ J hJ)
  intro P₁ _ P₂ _ hf
  by_contra hn
  push Not at hn
  obtain ⟨hn₂, hn₁⟩ := hn
  simp only [IsRPCFailure, IsThresholdFailure, not_forall, not_not] at hn₁
  obtain ⟨S, hS, hsim⟩ := hn₁
  refine hf S hS (hsim.comp_obs (hs P₂ hn₂) (fun k j hj =>
    mem_union_right _ (out_mem_of_mem G₁ hj)) ?_ ?_ ?_)
  · rw [toLeft_disjSum]
    exact subset_union_left
  · rw [toRight_disjSum]
    exact subset_union_left
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
    exact inr_mem_disjSum.mpr (mem_union_right _ (mem_image_of_mem _ hq))

/-- **Parallel composition.** The values of `ε` of the two gadgets add up. -/
theorem IsRPC.par {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {R₁ R₂ W₁ W₂ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂}
    {L₁ : Finset W₁} {L₂ : Finset W₂} {t : ℕ} {ε₁ ε₂ : K} (h₁ : IsRPC G₁ L₁ t p ε₁)
    (h₂ : IsRPC G₂ L₂ t p ε₂) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsRPC (G₁.par G₂) (L₁.disjSum L₂) t p (ε₁ + ε₂) := by
  intro J hJ
  let J₁ := fun k => J (.inl k)
  let J₂ := fun k => J (.inr k)
  refine failureFn_disjSum_le (F₂ := IsRPCFailure G₂ t J₂) (fun _ => IsRPCFailure G₁ t J₁)
    hp₀ hp₁ (h₁.nonneg hp₀ hp₁) ?_ (fun _ _ _ => h₁ J₁ fun k => hJ _) (h₂ J₂ fun k => hJ _)
  intro P₁ _ P₂ _ hf
  by_contra hn
  push Not at hn
  obtain ⟨hn₂, hn₁⟩ := hn
  simp only [IsRPCFailure, IsThresholdFailure, not_forall, not_not] at hn₁ hn₂
  obtain ⟨S₁, hS₁, hs₁⟩ := hn₁
  obtain ⟨S₂, hS₂, hs₂⟩ := hn₂
  refine hf (Sum.elim S₁ S₂) ?_ (hs₁.par_obs hs₂ ?_ ?_ ?_)
  · rintro (i | i)
    · exact hS₁ i
    · exact hS₂ i
  · rw [toLeft_disjSum]
    exact subset_union_left
  · rw [toRight_disjSum]
    exact subset_union_left
  · intro w hw
    obtain ⟨⟨k | k, j⟩, hq, rfl⟩ := mem_image.mp hw
    · exact inl_mem_disjSum.mpr (mem_union_right _
        (out_mem_of_mem G₁ (J := J₁) (mem_outPairs.mp hq)))
    · exact inr_mem_disjSum.mpr (mem_union_right _
        (out_mem_of_mem G₂ (J := J₂) (mem_outPairs.mp hq)))

/-- The gadget that permutes, renames, or removes sharings: output `k` is input `f k`. -/
def Gadget.rewire (n : ℕ) (V : Type*) (f : κ → ι) : Gadget ι κ n n V PUnit (ι × Fin n) :=
  (Gadget.wiring ι n V).comapOutputs f

omit [IsStrictOrderedRing K] in
/-- A change of the wiring is RPC with `ε = 0` when no wire leaks and no input goes to two
outputs. The wires do not leak here, because they are wires of the adjacent gadgets. A fan-out
needs a copy gadget. -/
theorem isRPC_rewire [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (n : ℕ)
    {f : κ → ι} (hf : Function.Injective f) (t : ℕ) :
    IsRPC (Gadget.rewire n V f) ∅ t p (0 : K) := by
  intro J hJ
  have hn : ¬ IsRPCFailure (Gadget.rewire n V f) t J ∅ := by
    intro h
    refine h (fun i => univ.filter fun j => ∃ k, f k = i ∧ j ∈ J k) ?_
      (simulatable_of_pointwise ?_)
    · intro i
      by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        refine (card_le_card fun j hj => ?_).trans (hJ k)
        obtain ⟨k', hk', hj⟩ := (mem_filter.mp hj).2
        exact hf hk' ▸ hj
      · rw [filter_eq_empty_iff.mpr fun j _ ⟨k, hk, _⟩ => hi ⟨k, hk⟩, card_empty]
        exact Nat.zero_le t
    · intro x x' hx r
      funext w
      obtain ⟨w, hw⟩ := w
      rw [empty_union] at hw
      obtain ⟨⟨k, j⟩, hq, rfl⟩ := mem_image.mp hw
      exact hx (f k) j (mem_filter.mpr ⟨mem_univ j, k, rfl, mem_outPairs.mp hq⟩)
  rw [failureFn_eq_sum, powerset_empty, sum_singleton]
  exact (ite_eq_right hn).le

end Compose

/-! ### Circuits of gadgets -/

/-- A finite type of sharings: the inputs or the outputs of a circuit of gadgets. -/
structure Port where
  /-- The index type. -/
  T : Type
  /-- The index type is finite. -/
  [fintype : Fintype T]
  /-- The equality of indices is decidable. -/
  [decEq : DecidableEq T]

namespace Port

instance (a : Port) : Fintype a.T := a.fintype

instance (a : Port) : DecidableEq a.T := a.decEq

/-- The disjoint union of two ports. -/
def sum (a b : Port) : Port := ⟨a.T ⊕ b.T⟩

end Port

/-- A gadget together with its types and with the set of its leaking wires. -/
structure LeakyGadget (n : ℕ) (V : Type) (a b : Port) where
  /-- The type of the random values. -/
  R : Type
  /-- The type of the wires. -/
  W : Type
  /-- The type of the random values is finite. -/
  [fintypeR : Fintype R]
  /-- The equality of wires is decidable. -/
  [decEqW : DecidableEq W]
  /-- The gadget. -/
  gadget : Gadget a.T b.T n n V R W
  /-- The wires that can leak. -/
  leak : Finset W

namespace LeakyGadget

variable {n : ℕ} {V : Type} {a b : Port}

instance (G : LeakyGadget n V a b) : Fintype G.R := G.fintypeR

instance (G : LeakyGadget n V a b) : DecidableEq G.W := G.decEqW

/-- Random probing composability of a gadget with its set of leaking wires. -/
def IsRPC [Fintype V] [DecidableEq V] {K : Type*} [CommRing K] [LE K]
    (G : LeakyGadget n V a b) (t : ℕ) (p ε : K) : Prop :=
  Masking.IsRPC G.gadget G.leak t p ε

end LeakyGadget

/-- A circuit of gadgets with `n` shares and values in `V`. The type parameters are the ports of
the inputs and of the outputs.

The constructor `rewire` has an injective function. Thus a sharing goes to at most one position,
and a fan-out needs a base gadget with two outputs (a copy gadget). This is the form of the
standard circuit compiler of Belaïd et al. (2020), Definition 3. -/
inductive GadgetCircuit (n : ℕ) (V : Type) : Port → Port → Type 1
  /-- One gadget. -/
  | base {a b : Port} (G : LeakyGadget n V a b) : GadgetCircuit n V a b
  /-- A permutation, a new name, or the removal of sharings. -/
  | rewire {a b : Port} (f : b.T ↪ a.T) : GadgetCircuit n V a b
  /-- Sequential composition: first `C₁`, then `C₂`. -/
  | comp {a b c : Port} (C₂ : GadgetCircuit n V b c) (C₁ : GadgetCircuit n V a b) :
      GadgetCircuit n V a c
  /-- Parallel composition. -/
  | par {a b c d : Port} (C₁ : GadgetCircuit n V a b) (C₂ : GadgetCircuit n V c d) :
      GadgetCircuit n V (a.sum c) (b.sum d)

namespace GadgetCircuit

variable {n : ℕ} {V : Type} {a b : Port}

/-- The number of the gadgets. A change of the wiring does not count. -/
def size {a b : Port} : GadgetCircuit n V a b → ℕ
  | base _ => 1
  | rewire _ => 0
  | comp C₂ C₁ => C₁.size + C₂.size
  | par C₁ C₂ => C₁.size + C₂.size

/-- The gadget of the complete circuit. The leaking wires are the leaking wires of all base
gadgets. -/
def toLeaky {a b : Port} : GadgetCircuit n V a b → LeakyGadget n V a b
  | base G => G
  | rewire f => { R := PUnit, W := _ × Fin n, gadget := Gadget.rewire n V f, leak := ∅ }
  | comp C₂ C₁ =>
    { R := C₁.toLeaky.R × C₂.toLeaky.R
      W := C₁.toLeaky.W ⊕ C₂.toLeaky.W
      gadget := C₂.toLeaky.gadget.comp C₁.toLeaky.gadget
      leak := C₁.toLeaky.leak.disjSum C₂.toLeaky.leak }
  | par C₁ C₂ =>
    { R := C₁.toLeaky.R × C₂.toLeaky.R
      W := C₁.toLeaky.W ⊕ C₂.toLeaky.W
      gadget := C₁.toLeaky.gadget.par C₂.toLeaky.gadget
      leak := C₁.toLeaky.leak.disjSum C₂.toLeaky.leak }

/-- Each base gadget of the circuit has the property `Q`. -/
def All (Q : ∀ {a b : Port}, LeakyGadget n V a b → Prop) {a b : Port} :
    GadgetCircuit n V a b → Prop
  | base G => Q G
  | rewire _ => True
  | comp C₂ C₁ => C₁.All Q ∧ C₂.All Q
  | par C₁ C₂ => C₁.All Q ∧ C₂.All Q

variable [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {t : ℕ} {p ε : K}

/-- A circuit of `m` gadgets that are `(t, p, ε)`-RPC is `(t, p, m * ε)`-RPC. -/
theorem isRPC (C : GadgetCircuit n V a b) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (h : C.All fun G => G.IsRPC t p ε) : C.toLeaky.IsRPC t p (C.size * ε) := by
  induction C with
  | base G =>
    rw [size, Nat.cast_one, one_mul]
    exact h
  | rewire f =>
    rw [size, Nat.cast_zero, zero_mul]
    exact isRPC_rewire n f.injective t
  | comp C₂ C₁ ih₂ ih₁ =>
    rw [size, Nat.cast_add, add_mul]
    exact Masking.IsRPC.comp (ih₂ h.2) (ih₁ h.1) h₀ h₁
  | par C₁ C₂ ih₁ ih₂ =>
    rw [size, Nat.cast_add, add_mul]
    exact Masking.IsRPC.par (ih₁ h.1) (ih₂ h.2) h₀ h₁

/-- **The composition theorem** (Belaïd et al. 2020, Theorem 1). A circuit of `m` base gadgets that
are `(t, p, ε)`-RPC is `(p, m * ε)`-random probing secure, for each encoding for which `t`
shares do not depend on the secret. The leaking wires are the disjoint union of the sets `leak` of
the base gadgets. -/
theorem isRandomProbingSecure (C : GadgetCircuit n V a b) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (h : C.All fun G => G.IsRPC t p ε) {enc : Encoding n V} (henc : enc.IsPrivate t) :
    IsRandomProbingSecure C.toLeaky.gadget enc C.toLeaky.leak p (C.size * ε) :=
  Masking.IsRPC.isRandomProbingSecure (C.isRPC h₀ h₁ h) h₀ h₁ henc

end GadgetCircuit

end Masking
