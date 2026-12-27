/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Composition
public import Masking.Gadgets.HighOrderB2A

/-!
# PINI for the conversions of the library

The definition of PINI has only share indices. The groups of the sharings do not occur in it.
Thus `Masking.IsPINI` applies to a conversion that has the same number of input shares and output
shares.

## Which conversions are PINI

* `Masking.goubinSNI`, and `Masking.bczB2A` with `1 ≤ n` shares, are PINI for each order. The reason: a
  gadget with one input and at most one output that is `(n - 1)`-SNI is PINI for each order
  (`Masking.IsSNI.isPINI_each_order`). The security content is the SNI property for the order `n - 1`.
  For the orders `n` and above, the simulator of PINI can request all the share indices. For `n = 1`
  the order `n - 1` is zero, and the statement has no security content.
* `Masking.goubinB2A` and `Masking.goubinA2B` are not PINI for two or more bits and an order `1 ≤ t`. The
  first output share is a function of the two input shares, and no random value hides it.
  The exact condition is `t = 0 ∨ k ≤ 1`, see `Masking.goubinB2A_isPINI_iff_order` and
  `Masking.goubinA2B_isPINI_iff_order` in the file `OneRand.lean`. For `k = 0` there is only one word.
  For `k = 1` the addition, the subtraction, and the XOR are the same operation.

## Changes of a conversion that is not PINI

* **A second gadget is not sufficient for two or more bits.** The wires of the first gadget are also
  wires of `Masking.Gadget.comp`. Thus a composition that is non-interfering has a first gadget that is
  non-interfering (`Masking.IsNI.of_comp`, for a second random space that is finite and not empty). Let
  `2 ≤ k` and `1 ≤ t`. Then no gadget with one input, one output, and two shares on each side gives a
  `t`-PINI gadget after `goubinB2A` or `goubinA2B`. A refresh of the output is such a gadget. For
  `k ≤ 1` the two conversions are PINI, and no change is necessary.
* **A uniform refresh before the gadget is sufficient.** The hypotheses of
  `Masking.IsProbingSecure.isSNI_one_of_uniform_refresh` are: the refresh is 1-NI; for each fixed input,
  its output is a tuple of independent uniform sharings; the encoding of these sharings is surjective;
  the second gadget is first-order probing secure for this encoding. The conclusion is 1-SNI. A
  hypothesis on the output only is not sufficient, because the internal wires of the refresh are also
  wires of the composition.
* **At least one random value is necessary.** Let a correct Boolean to arithmetic or arithmetic to
  Boolean conversion have two shares and `2 ≤ k` bits, and let it be 1-PINI. Then its random space does
  not have only one element. A circuit over `wordSignature k` has at least one random word
  (`Masking.one_le_randCount_of_isPINI_b2a`, `Masking.one_le_randCount_of_isPINI_a2b`). These theorems
  are for PINI, and they give no number of random bits. For 1-SNI there is a bound in bits, see
  `Masking.Security.MixedPINI.Randomness`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {ι κ μ : Type*} {nI nM nO n k : ℕ} {V R R₁ R₂ W W₁ W₂ : Type*}

/-! ### Strong non-interference gives PINI for one input and one output -/

section

variable [Fintype R] [DecidableEq V] [DecidableEq W] [Fintype κ]

/-- Each gadget is PINI for the order zero, because there is no observation. -/
theorem MixedPINI.isPINI_zero (G : Gadget ι κ n n V R W) : IsPINI G 0 := by
  intro P A hP
  refine ⟨∅, Nat.zero_le _, simulatable_of_pointwise fun x x' _ r => funext fun w => ?_⟩
  have hP' : P = ∅ := Finset.card_eq_zero.mp (by omega)
  have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hP' hA
  have hw := w.property
  simp [Gadget.outWiresAt, Gadget.outWires] at hw

/-- A gadget with `n` shares that is `(n - 1)`-PINI is PINI for each order. For the orders `n` and above
the simulator can request all the share indices. Thus these orders have no security content. -/
theorem IsPINI.each_order {G : Gadget ι κ n n V R W} (h : IsPINI G (n - 1)) (t : ℕ) :
    IsPINI G t :=
  isPINIOn_id_iff.mp ((isPINIOn_id_iff.mpr h).of_card_le (by simp; omega) t)

/-- A gadget with one input and at most one output that is strongly non-interfering for the order
`n - 1` is probe-isolating non-interfering for each order. -/
theorem IsSNI.isPINI_each_order [Unique ι] [Subsingleton κ] {G : Gadget ι κ n n V R W}
    (h : IsSNI G (n - 1)) (t : ℕ) : IsPINI G t :=
  (isPINIOn_id_iff.mp (h.isPINIOn id Function.injective_id)).each_order t

/-- To prove first-order probe-isolating non-interference for a gadget with one output sharing, examine
each wire. A probe can use one share index. An output share can use its own index only.
For two output sharings the statement is false: a request for one share index gives one output share of
each output sharing, and their joint distribution is important. -/
theorem isPINI_one_of_wire (G : Gadget ι (Fin 1) n n V R W)
    (hwire : ∀ w, ∃ S : Finset (Fin n), S.card ≤ 1 ∧ Simulatable (G.wire w) fun _ => S)
    (hout : ∀ j, Simulatable (G.wire (G.out 0 j)) fun _ => {j}) : IsPINI G 1 := by
  have single (w : W) {S : ι → Finset (Fin n)} (h : Simulatable (G.wire w) S) :
      Simulatable (G.obs {w}) S := by
    have he : G.obs {w} = fun x r (_ : ({w} : Finset W)) => G.wire w x r := by
      funext x r v
      exact congrArg (fun z => G.wire z x r) (Finset.mem_singleton.mp v.property)
    rw [he]
    exact h.comp fun y _ => y
  have none : G.outWiresAt ∅ = ∅ := by simp [Gadget.outWiresAt, Gadget.outWires]
  have one (j : Fin n) : G.outWiresAt {j} = {G.out 0 j} := by
    ext w
    simp [Gadget.outWiresAt, Gadget.outWires]
  intro P A hP
  by_cases hp : P.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hp
    obtain ⟨S, hS, hs⟩ := hwire w
    refine ⟨S, by simpa using hS, ?_⟩
    rw [show A = ∅ from Finset.card_eq_zero.mp (by omega), none, Finset.union_empty,
      Finset.empty_union]
    exact single w hs
  · have hP₀ : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst P
    refine ⟨∅, le_rfl, ?_⟩
    by_cases ha : A.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ha
      rw [one, Finset.empty_union, Finset.union_empty]
      exact single _ (hout j)
    · rw [show A = ∅ from Finset.card_eq_zero.mp (by omega), none]
      exact simulatable_of_pointwise fun _ _ _ _ =>
        funext fun w => absurd w.property (Finset.notMem_empty _)

/-- For a gadget with one output sharing, first-order probe-isolating non-interference is a property of
the individual wires. A decision procedure for the right side enumerates the individual wires and the
output indices. The decision procedure for `Masking.IsPINI` enumerates all sets of wires. -/
theorem isPINI_one_iff_wire (G : Gadget ι (Fin 1) n n V R W) :
    IsPINI G 1 ↔
      (∀ w, ∃ S : Finset (Fin n), S.card ≤ 1 ∧ Simulatable (G.wire w) fun _ => S) ∧
        ∀ j, Simulatable (G.wire (G.out 0 j)) fun _ => {j} := by
  refine ⟨fun h => ⟨fun w => ?_, fun j => ?_⟩, fun h => isPINI_one_of_wire G h.1 h.2⟩
  · obtain ⟨S, hS, hs⟩ := h {w} ∅ (by simp)
    rw [Finset.empty_union] at hs
    exact ⟨S, by simpa using hS,
      hs.comp fun o => o ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩⟩
  · obtain ⟨S, hS, hs⟩ := h ∅ {j} (by simp)
    rw [show S = ∅ from Finset.card_eq_zero.mp (by simpa using hS), Finset.union_empty] at hs
    exact hs.comp fun o => o ⟨G.out 0 j, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(0, j), by simp, rfl⟩)⟩

omit [Fintype κ] in
/-- First-order strong non-interference is a property of the individual wires, for all numbers of inputs
and outputs. -/
theorem isSNI_one_iff_wire (G : Gadget ι κ nI nO V R W) :
    IsSNI G 1 ↔
      (∀ w, ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ 1) ∧ Simulatable (G.wire w) S) ∧
        ∀ l j, Simulatable (G.wire (G.out l j)) fun _ => ∅ := by
  refine ⟨fun h => ⟨fun w => ?_, fun l j => ?_⟩, fun h => isSNI_one_of_wire G h.1 h.2⟩
  · obtain ⟨S, hS, hs⟩ := h {w} ∅ (by simp)
    exact ⟨S, fun i => by simpa using hS i,
      hs.comp fun o => o ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩⟩
  · obtain ⟨S, hS, hs⟩ := h ∅ {(l, j)} (by simp)
    rw [show S = fun _ => ∅ from
      funext fun i => Finset.card_eq_zero.mp (by simpa using hS i)] at hs
    exact hs.comp fun o => o ⟨G.out l j, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(l, j), by simp, rfl⟩)⟩

end

/-- Coron's variant of Goubin's conversion is probe-isolating non-interfering for each order. -/
theorem goubinSNI_isPINI (k t : ℕ) : IsPINI ((goubinSNI k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (goubinSNI_isSNI k) t

/-- The conversion of Bettale, Coron and Zeitoun is probe-isolating non-interfering for each
order, each number of shares `1 ≤ n`, and each word size. -/
theorem bczB2A_isPINI (n k : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    IsPINI ((bczB2A n k).toGadget (wordInterp k)) t :=
  (bczB2A_isSNI n k hn).isPINI_each_order t

/-! ### The conversions of Goubin are not PINI -/

/-- A probe that is a function `f` of the two input shares, without a random value, needs the two
shares if `f` depends on each of its arguments. -/
theorem MixedPINI.not_isNI_one_of_two_shares [Fintype R] [Nonempty R] [DecidableEq V]
    {G : Gadget (Fin 1) κ 2 nO V R W} {w : W} {f : V → V → V}
    (hw : ∀ x r, G.wire w x r = f (x 0 0) (x 0 1)) {a a' b c d d' : V}
    (h₀ : f a b ≠ f a' b) (h₁ : f c d ≠ f c d') : ¬ IsNI G 1 := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {w} (by simp)
  obtain ⟨r⟩ := ‹Nonempty R›
  have eq (x x' : Fin 1 → Fin 2 → V) (hx : AgreeOn S x x') :
      f (x 0 0) (x 0 1) = f (x' 0 0) (x' 0 1) := by
    obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
    exact (hw x r).symm.trans ((congrFun (he r) ⟨w, by simp⟩).symm.trans (hw x' _))
  have hc : ¬ ((0 : Fin 2) ∈ S 0 ∧ (1 : Fin 2) ∈ S 0) := by
    rintro ⟨h, h'⟩
    exact absurd (Finset.card_le_one.mp ((hS 0).trans (by simp)) _ h _ h') (by decide)
  by_cases h : (0 : Fin 2) ∈ S 0
  · refine h₁ (eq (fun _ => ![c, d]) (fun _ => ![c, d']) fun i j hj => ?_)
    rw [Subsingleton.elim i 0] at hj
    have hj' : j = 0 := by
      have : j ≠ 1 := fun e => hc ⟨h, e ▸ hj⟩
      omega
    subst j
    rfl
  · refine h₀ (eq (fun _ => ![a, b]) (fun _ => ![a', b]) fun i j hj => ?_)
    rw [Subsingleton.elim i 0] at hj
    have hj' : j = 1 := by
      have : j ≠ 0 := fun e => h (e ▸ hj)
      omega
    subst j
    rfl

/-- For two or more bits, the words `0` and `2` are different. -/
theorem word_two_ne_zero (hk : 2 ≤ k) : (1 : BitVec k) + 1 ≠ 0 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
    Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at h

private theorem word_one_ne_zero (hk : 2 ≤ k) : (1 : BitVec k) ≠ 0 :=
  fun h => word_two_ne_zero hk (by rw [h]; simp)

/-- Goubin's arithmetic to Boolean conversion is not non-interfering for the order one and two or more
bits: the first output share uses the two input shares. With `Masking.IsNI.mono` this gives the same
result for each order `1 ≤ t`. -/
theorem goubinA2B_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinA2B k).toGadget (wordInterp k)) 1 := by
  have : Nonempty (Fin (goubinA2B k).randCount → BitVec k) := ⟨fun _ => 0⟩
  refine MixedPINI.not_isNI_one_of_two_shares (w := (goubinA2B k).out 0 0)
    (f := fun a b => (a + b) ^^^ b) (fun x r => congrFun (goubinA2B_output k x r) 0)
    (a := 0) (a' := 1) (b := 0) (c := 1) (d := 0) (d' := 1) ?_ ?_
  · simpa using (word_one_ne_zero hk).symm
  · intro h
    have h : (1 : BitVec k) = (1 + 1) ^^^ 1 := by simpa using h
    have h := congrArg (· ^^^ (1 : BitVec k)) h
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h
    exact word_two_ne_zero hk h.symm

/-- Goubin's Boolean to arithmetic conversion is not PINI for two or more bits and an order `1 ≤ t`. -/
theorem goubinB2A_not_isPINI (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ¬ IsPINI ((goubinB2A k).toGadget (wordInterp k)) t :=
  fun h => goubinB2A_not_isNI k hk (h.isNI.mono ht)

/-- Goubin's arithmetic to Boolean conversion is not PINI for two or more bits and an order `1 ≤ t`. -/
theorem goubinA2B_not_isPINI (k t : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ¬ IsPINI ((goubinA2B k).toGadget (wordInterp k)) t :=
  fun h => goubinA2B_not_isNI k hk (h.isNI.mono ht)

/-! ### For two or more bits, a second gadget after Goubin's conversions is not sufficient -/

section

variable [Fintype R₁] [Fintype R₂] [DecidableEq V]

omit [DecidableEq V] in
/-- A random value that the observation does not use can be removed from a simulation. -/
theorem Simulatable.of_fst {Ω : Type*} [DecidableEq Ω] [Nonempty R₂]
    {obs : (ι → Fin nI → V) → R₁ → Ω} {S : ι → Finset (Fin nI)}
    (h : Simulatable (fun x (r : R₁ × R₂) => obs x r.1) S) : Simulatable obs S := by
  intro x x' hx v
  have h := (h x x' hx).count_eq v
  rw [count_fst (R' := R₂) (obs x), count_fst (R' := R₂) (obs x')] at h
  rw [Nat.eq_of_mul_eq_mul_right Fintype.card_pos h]

omit [DecidableEq V] in
/-- A random value that the observation does not use can be added to a simulation. -/
theorem Simulatable.fst {Ω : Type*} [DecidableEq Ω] {obs : (ι → Fin nI → V) → R₁ → Ω}
    {S : ι → Finset (Fin nI)} (h : Simulatable obs S) :
    Simulatable (fun x (r : R₁ × R₂) => obs x r.1) S := by
  intro x x' hx v
  rw [count_fst (R' := R₂) (obs x), count_fst (R' := R₂) (obs x'), (h x x' hx).count_eq v]

/-- If a sequential composition is non-interfering, then the first gadget is non-interfering. The reason:
the wires of the first gadget are wires of the composition. The random space of the second gadget must
be finite and not empty. The numbers of inputs, outputs, and shares are arbitrary.
Thus a second gadget cannot repair a first gadget that is not non-interfering. -/
theorem IsNI.of_comp [Nonempty R₂] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h : IsNI (G₂.comp G₁) t) : IsNI G₁ t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h (P.map Function.Embedding.inl) (by simpa using hP)
  refine ⟨S, fun i => by simpa using hS i, Simulatable.of_fst (R₂ := R₂) ?_⟩
  exact hs.comp fun o (w : P) =>
    o ⟨Sum.inl w.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩

end

/-- Let `2 ≤ k` and `1 ≤ t`. No gadget `G₂` with one input, one output, and two shares on each side gives
a `t`-PINI gadget after `goubinB2A`. The random space of `G₂` is finite and not empty. The gadget `G₂` can
be a refresh of the output. -/
theorem comp_goubinB2A_not_isPINI [Fintype R₂] [Nonempty R₂] [DecidableEq W₂] (k t : ℕ)
    (hk : 2 ≤ k) (ht : 1 ≤ t) (G₂ : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R₂ W₂) :
    ¬ IsPINI (G₂.comp ((goubinB2A k).toGadget (wordInterp k))) t :=
  fun h => goubinB2A_not_isNI k hk (h.isNI.mono ht).of_comp

/-- Let `2 ≤ k` and `1 ≤ t`. No gadget `G₂` with one input, one output, and two shares on each side gives
a `t`-PINI gadget after `goubinA2B`. The random space of `G₂` is finite and not empty. The gadget `G₂` can
be a refresh of the output. -/
theorem comp_goubinA2B_not_isPINI [Fintype R₂] [Nonempty R₂] [DecidableEq W₂] (k t : ℕ)
    (hk : 2 ≤ k) (ht : 1 ≤ t) (G₂ : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R₂ W₂) :
    ¬ IsPINI (G₂.comp ((goubinA2B k).toGadget (wordInterp k))) t :=
  fun h => goubinA2B_not_isNI k hk (h.isNI.mono ht).of_comp

/-! ### A uniform 1-NI refresh before the gadget is sufficient -/

/-- Let `G₁` be 1-NI. For each fixed input `x` of `G₁`, let its output be a tuple of independent uniform
sharings of some secrets `s`. Let the encoding of these sharings be surjective, and let `G₂` be first-order
probing secure for this encoding. Then the composition is 1-SNI.
Thus a uniform refresh that is 1-NI, before a conversion that is only probing secure, gives a conversion
that is 1-SNI. The hypothesis on the output of `G₁` says nothing about the internal wires of `G₁`. The
hypothesis 1-NI is for these wires. -/
theorem IsProbingSecure.isSNI_one_of_uniform_refresh [Fintype R₁] [Fintype R₂] [Fintype V]
    [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂] [Fintype κ] [DecidableEq κ]
    {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁} {enc : Encoding nM V}
    (h₂ : IsProbingSecure G₂ enc 1) (h₁ : IsNI G₁ 1) (henc : enc.IsSurjective)
    (hU : ∀ x, ∃ s : κ → V, SameDist (G₁.output x)
      fun (y : (i : κ) → enc.Sharing (s i)) i => (y i).1) : IsSNI (G₂.comp G₁) 1 := by
  have second (w : W₂) : Simulatable ((G₂.comp G₁).wire (.inr w)) fun _ => ∅ := by
    intro x x' _
    obtain ⟨s, hs⟩ := hU x
    obtain ⟨s', hs'⟩ := hU x'
    have secure : SameDist
        (fun p : ((i : κ) → enc.Sharing (s i)) × R₂ => G₂.wire w (fun i => (p.1 i).1) p.2)
        (fun p : ((i : κ) → enc.Sharing (s' i)) × R₂ => G₂.wire w (fun i => (p.1 i).1) p.2) :=
      (h₂ {w} (by simp) s s').comp fun o => o ⟨w, by simp⟩
    have e := hs.bind fun y (r : R₂) => G₂.wire w y r
    have e' := hs'.bind fun y (r : R₂) => G₂.wire w y r
    have ne (a : κ → V) : Nonempty ((i : κ) → enc.Sharing (a i)) :=
      ⟨fun i => ⟨(henc (a i)).choose, (henc (a i)).choose_spec⟩⟩
    have := ne s
    have := ne s'
    cases isEmpty_or_nonempty R₂ with
    | inl h =>
      intro v
      simp only [Fintype.card_eq_zero (α := R₁ × R₂), Nat.mul_zero]
    | inr h => exact (e.trans secure).trans e'.symm
  apply isSNI_one_of_wire
  · rintro (w | w)
    · obtain ⟨S, hS, hs⟩ := h₁ {w} (by simp)
      refine ⟨S, fun i => by simpa using hS i, Simulatable.fst (obs := G₁.wire w) ?_⟩
      exact hs.comp fun o => o ⟨w, by simp⟩
    · exact ⟨fun _ => ∅, by simp, second w⟩
  · exact fun l j => second (G₂.out l j)

/-! ### At least one random value is necessary for PINI, for two or more bits -/

/-- Without a random value, an output share of a PINI gadget with two shares is a function of the
input share with the same index. -/
private theorem output_eq_of_isPINI [Fintype R] [Subsingleton R] [DecidableEq V] [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) 2 2 V R W} (h : IsPINI G 1) (r : R) (j : Fin 2)
    {x x' : Fin 1 → Fin 2 → V} (hx : x 0 j = x' 0 j) :
    G.output x r 0 j = G.output x' r 0 j := by
  obtain ⟨B, hB, hs⟩ := h ∅ {j} (by simp)
  have hB : B = ∅ := Finset.card_eq_zero.mp (by simpa using hB)
  subst B
  have ha : AgreeOn (fun _ => {j} ∪ ∅) x x' := by
    intro i l hl
    rw [Finset.union_empty, Finset.mem_singleton] at hl
    rw [Subsingleton.elim i 0, hl]
    exact hx
  obtain ⟨e, he⟩ := (hs x x' ha).exists_equiv
  have hw : G.out 0 j ∈ ∅ ∪ G.outWiresAt {j} :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), by simp, rfl⟩)
  have h := (congrFun (he r) ⟨_, hw⟩).symm
  rw [Subsingleton.elim (e r) r] at h
  exact h

/-- Let a correct Boolean to arithmetic conversion with two shares have a random space with exactly one
element (that is, no random value). Then it is not 1-PINI, for two or more bits. -/
theorem not_isPINI_b2a_of_subsingleton [Fintype R] [Subsingleton R] [Nonempty R] [DecidableEq W]
    (hk : 2 ≤ k) {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}
    (hG : Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s) :
    ¬ IsPINI G 1 := by
  intro h
  obtain ⟨r⟩ := ‹Nonempty R›
  let u (a b : BitVec k) := G.output (fun _ => ![a, b]) r 0 0
  let v (a b : BitVec k) := G.output (fun _ => ![a, b]) r 0 1
  have hu (a b b' : BitVec k) : u a b = u a b' := output_eq_of_isPINI h r 0 rfl
  have hv (a a' b : BitVec k) : v a b = v a' b := output_eq_of_isPINI h r 1 rfl
  have hs (a b : BitVec k) : u a b + v a b = a ^^^ b := by
    have h := hG (fun _ => ![a, b]) r 0
    simp only [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two] at h
    exact h
  have h₀ : u 0 0 + v 0 0 = 0 := (hs 0 0).trans (by simp)
  have h₁ : u 1 0 + v 0 0 = 1 := by rw [hv 0 1 0]; exact (hs 1 0).trans (by simp)
  have h₂ : u 0 0 + v 0 1 = 1 := by rw [hu 0 0 1]; exact (hs 0 1).trans (by simp)
  have h₃ : u 1 0 + v 0 1 = 0 := by rw [hu 1 0 1, hv 0 1 1]; exact (hs 1 1).trans (by simp)
  apply word_two_ne_zero hk
  calc (1 : BitVec k) + 1 = (u 1 0 + v 0 0) + (u 0 0 + v 0 1) := by rw [h₁, h₂]
    _ = (u 1 0 + v 0 1) + (u 0 0 + v 0 0) := by ac_rfl
    _ = 0 := by rw [h₀, h₃]; simp

/-- Let a correct arithmetic to Boolean conversion with two shares have a random space with exactly one
element (that is, no random value). Then it is not 1-PINI, for two or more bits. -/
theorem not_isPINI_a2b_of_subsingleton [Fintype R] [Subsingleton R] [Nonempty R] [DecidableEq W]
    (hk : 2 ≤ k) {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}
    (hG : Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s) :
    ¬ IsPINI G 1 := by
  intro h
  obtain ⟨r⟩ := ‹Nonempty R›
  let u (a b : BitVec k) := G.output (fun _ => ![a, b]) r 0 0
  let v (a b : BitVec k) := G.output (fun _ => ![a, b]) r 0 1
  have hu (a b b' : BitVec k) : u a b = u a b' := output_eq_of_isPINI h r 0 rfl
  have hv (a a' b : BitVec k) : v a b = v a' b := output_eq_of_isPINI h r 1 rfl
  have hs (a b : BitVec k) : u a b ^^^ v a b = a + b := by
    have h := hG (fun _ => ![a, b]) r 0
    simp only [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two] at h
    exact h
  have h₀ : u 0 0 ^^^ v 0 0 = 0 := (hs 0 0).trans (by simp)
  have h₁ : u 1 0 ^^^ v 0 0 = 1 := by rw [hv 0 1 0]; exact (hs 1 0).trans (by simp)
  have h₂ : u 0 0 ^^^ v 0 1 = 1 := by rw [hu 0 0 1]; exact (hs 0 1).trans (by simp)
  have h₃ : u 1 0 ^^^ v 0 1 = 1 + 1 := by rw [hu 1 0 1, hv 0 1 1]; exact hs 1 1
  apply word_two_ne_zero hk
  calc (1 : BitVec k) + 1 = (u 1 0 ^^^ v 0 1) ^^^ (u 0 0 ^^^ v 0 0) := by rw [h₀, h₃]; simp
    _ = (u 1 0 ^^^ v 0 0) ^^^ (u 0 0 ^^^ v 0 1) := by ac_rfl
    _ = 0 := by rw [h₁, h₂]; simp

/-- A correct circuit over `wordSignature k` for the Boolean to arithmetic conversion with two shares that
is 1-PINI has at least one random word input, for two or more bits. -/
theorem one_le_randCount_of_isPINI_b2a (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 1 ≤ c.randCount := by
  by_contra hr
  have : IsEmpty (Fin c.randCount) := Fin.isEmpty_iff.mpr (by omega)
  exact not_isPINI_b2a_of_subsingleton hk hc h

/-- A correct circuit over `wordSignature k` for the arithmetic to Boolean conversion with two shares that
is 1-PINI has at least one random word input, for two or more bits. -/
theorem one_le_randCount_of_isPINI_a2b (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 1 ≤ c.randCount := by
  by_contra hr
  have : IsEmpty (Fin c.randCount) := Fin.isEmpty_iff.mpr (by omega)
  exact not_isPINI_a2b_of_subsingleton hk hc h

end Masking
