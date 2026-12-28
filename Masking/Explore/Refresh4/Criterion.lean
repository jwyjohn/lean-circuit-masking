/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# A criterion for the strong non-interference of a refresh with a mask layer

Many refresh gadgets have the same form. Output share `i` is `x i ⊕ t i`, and the value of each mask
`t i` is a function of the random words only.
This file gives a condition on the random words only that is sufficient for `N`-strong
non-interference.

The criterion says nothing about the correctness of the gadget. The gadget keeps the secret only if
the XOR of the masks is zero. The structure `Masking.IsMaskRefresh` does not contain this condition.
For example, the gadget with the outputs `x i ⊕ r i` and `n` independent random words satisfies the
criterion, but it does not keep the secret. Thus each concrete gadget needs a separate proof of
`Masking.Implements`.

This file also gives the characterisation of perfect simulation for XOR-linear observations.

## Main definitions

* `Masking.IsMaskRefresh G t L`: a description of the wires of `G`. Output share `i` is `x i ⊕ t i r`.
  Each wire is an arbitrary function of one input share, or of one output share, or of one word
  `L a r` that does not use the shares. The words `t` and `L` are XOR-linear.
* `Masking.MasksIndependent t L N`: a condition on the changes of the words `t` and `L`. It has this
  meaning only if `t` and `L` are XOR-linear.

## Main statements

* `Masking.simulatable_iff_of_xorLinear`: the characterisation of perfect simulation.
* `Masking.IsMaskRefresh.isSNI`: the criterion.
* `Masking.masksIndependent_of_le_five`: for at most five shares, it is sufficient to examine
  sets with at most one word `L a r`.
-/

@[expose] public section

namespace Masking

variable {k m n : ℕ} {A W : Type*}

/-! ### Perfect simulation of XOR-linear observations -/

/-- The lemma `BitVec.xor_zero` for the zero of the type class `Zero`. -/
theorem Refresh4.xor_zero_word (a : BitVec k) : a ^^^ 0 = a := BitVec.xor_zero

/-- The XOR with a fixed vector is a permutation of the random values. -/
def xorShift (δ : Fin m → BitVec k) : (Fin m → BitVec k) ≃ (Fin m → BitVec k) where
  toFun r q := r q ^^^ δ q
  invFun r q := r q ^^^ δ q
  left_inv r := by funext q; simp [BitVec.xor_assoc]
  right_inv r := by funext q; simp [BitVec.xor_assoc]

@[simp]
theorem xorShift_apply (δ r : Fin m → BitVec k) (q : Fin m) :
    xorShift δ r q = r q ^^^ δ q := rfl

/-- **Characterisation of perfect simulation for XOR-linear observations.**
Let each observed word be XOR-linear in the shares and the random words together. The hypothesis
`hobs` has no constant term. The observation is simulatable from the shares in `S` if and only if, for
each input `x` that is zero on `S`, one random value cancels `x` in all observed words.

The theorem is a statement about this cancellation only. `Masking.simulatable_iff_neededShares` extends
it to observations with a constant term. A checker that uses the rows of a matrix over `GF(2)` needs one
more step: the equivalence of the cancellation with a condition on the row space. The library has no
proof of this step. The checker in `MaskingTest/Explore/Refresh4/Checker.lean` uses it without a
proof. -/
theorem simulatable_iff_of_xorLinear {ι P : Type*} [Fintype P]
    (obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k)
    (hobs : ∀ x x' r r' p, obs (fun i j => x i j ^^^ x' i j) (fun q => r q ^^^ r' q) p =
      obs x r p ^^^ obs x' r' p)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔
      ∀ x, (∀ i, ∀ j ∈ S i, x i j = 0) → ∃ r, ∀ p, obs x r p = 0 := by
  have zero : ∀ p, obs (fun _ _ => 0) (fun _ => 0) p = 0 := by
    intro p
    have h := hobs (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) p
    simp only [BitVec.xor_self] at h
    exact h
  constructor
  · intro h x hx
    obtain ⟨e, he⟩ := (h (fun _ _ => 0) x (fun i j hj => (hx i j hj).symm)).exists_equiv
    exact ⟨e fun _ => 0, fun p => (congrFun (he fun _ => 0) p).trans (zero p)⟩
  · intro h x x' hx
    obtain ⟨δ, hδ⟩ := h (fun i j => x i j ^^^ x' i j) (fun i j hj => by simp [hx i j hj])
    refine sameDist_of_equiv (xorShift δ) fun r => funext fun p => ?_
    have e := hobs x (fun i j => x i j ^^^ x' i j) r δ p
    rw [hδ p, Refresh4.xor_zero_word] at e
    simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at e
    exact e

/-! ### Refresh gadgets with a mask layer -/

/-- A description of the wires of the gadget `G`. Output share `i` is `x i ⊕ t i r`. The value of each
wire is an arbitrary function `g` of one input share, or of one output share, or of one word `L a r`.
The words `t i` and `L a` are XOR-linear in the random words, and they do not use the shares. The
functions `g` do not have to be linear.

The structure does not say that the XOR of the masks `t i r` is zero. Thus it does not say that `G`
keeps the secret. -/
structure IsMaskRefresh (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) (Fin m → BitVec k) W)
    (t : Fin n → (Fin m → BitVec k) → BitVec k) (L : A → (Fin m → BitVec k) → BitVec k) :
    Prop where
  /-- The output shares. -/
  output : ∀ i x r, G.wire (G.out 0 i) x r = x 0 i ^^^ t i r
  /-- The form of each wire. -/
  wire : ∀ w, (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (x 0 i)) ∨
    (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (x 0 i ^^^ t i r)) ∨
    (∃ a, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (L a r))
  /-- The masks are XOR-linear. -/
  mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r'
  /-- The other random words are XOR-linear. -/
  rand_xor : ∀ a r r', L a (fun q => r q ^^^ r' q) = L a r ^^^ L a r'

/-- A condition on the changes of the random words. For each choice `U` of words `L a` and each set `O`
of output shares, a set `T ⊆ O` with `|T| ≤ |U|` exists with this property: for each target `d` that
is zero on `T`, some `δ` gives `L a δ = 0` for `a ∈ U` and `t i δ = d i` for `i ∈ O`.

Let `t` and `L` be XOR-linear, as in `Masking.IsMaskRefresh`. Then the replacement of `r` by `r ⊕ δ`
keeps the words `L a r` for `a ∈ U` and the masks in `T`, and it changes the other masks in `O` by an
arbitrary given value. Without XOR-linearity the condition does not have this meaning. -/
def MasksIndependent (t : Fin n → (Fin m → BitVec k) → BitVec k)
    (L : A → (Fin m → BitVec k) → BitVec k) (N : ℕ) : Prop :=
  ∀ (U : Finset A) (O : Finset (Fin n)), U.card + O.card ≤ N →
    ∃ T ⊆ O, T.card ≤ U.card ∧ ∀ d : Fin n → BitVec k, (∀ i ∈ T, d i = 0) →
      ∃ δ, (∀ a ∈ U, L a δ = 0) ∧ ∀ i ∈ O, t i δ = d i

/-- **The criterion.** A gadget with the wires of `Masking.IsMaskRefresh` is `N`-SNI if its words
satisfy `Masking.MasksIndependent`. The correctness of the gadget is a separate statement. -/
theorem IsMaskRefresh.isSNI [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) (Fin m → BitVec k) W}
    {t : Fin n → (Fin m → BitVec k) → BitVec k} {L : A → (Fin m → BitVec k) → BitVec k}
    (h : IsMaskRefresh G t L) {N : ℕ} (hm : MasksIndependent t L N) : IsSNI G N := by
  classical
  have kinds : ∀ w, ∃ κ : (Fin n ⊕ Fin n) ⊕ A, ∃ g : BitVec k → BitVec k, ∀ x r,
      G.wire w x r = g (match κ with
        | .inl (.inl i) => x 0 i
        | .inl (.inr i) => x 0 i ^^^ t i r
        | .inr a => L a r) := by
    intro w
    rcases h.wire w with ⟨i, g, e⟩ | ⟨i, g, e⟩ | ⟨a, g, e⟩
    · exact ⟨.inl (.inl i), g, e⟩
    · exact ⟨.inl (.inr i), g, e⟩
    · exact ⟨.inr a, g, e⟩
  choose κ g hg using kinds
  intro P O hPO
  let K := P.image κ
  let O' := O.image Prod.snd
  have hK : K.toLeft.toLeft.card + K.toLeft.toRight.card + K.toRight.card ≤ P.card := by
    rw [Finset.card_toLeft_add_card_toRight, Finset.card_toLeft_add_card_toRight]
    exact Finset.card_image_le
  have hO : O'.card ≤ O.card := Finset.card_image_le
  obtain ⟨T, -, hTc, hT⟩ := hm K.toRight (O' ∪ K.toLeft.toRight) (by
    have := Finset.card_union_le O' K.toLeft.toRight
    omega)
  refine ⟨fun _ => K.toLeft.toLeft ∪ T, fun _ => ?_, ?_⟩
  · have := Finset.card_union_le K.toLeft.toLeft T
    show (K.toLeft.toLeft ∪ T).card ≤ P.card
    omega
  · intro x x' hx
    obtain ⟨δ, hU, hD⟩ := hT (fun i => x 0 i ^^^ x' 0 i) (fun i hi => by
      simp [hx 0 i (Finset.mem_union_right _ hi)])
    have out : ∀ i ∈ O' ∪ K.toLeft.toRight, ∀ r,
        x' 0 i ^^^ t i (xorShift δ r) = x 0 i ^^^ t i r := by
      intro i hi r
      have e := h.mask_xor i r δ
      rw [hD i hi] at e
      rw [show xorShift δ r = fun q => r q ^^^ δ q from rfl, e]
      have c : x' 0 i ^^^ (t i r ^^^ (x 0 i ^^^ x' 0 i)) =
          (x' 0 i ^^^ x' 0 i) ^^^ (x 0 i ^^^ t i r) := by ac_rfl
      rw [c, BitVec.xor_self, BitVec.zero_xor]
    refine sameDist_of_equiv (xorShift δ) fun r => funext fun w => ?_
    change G.wire w.1 x' (xorShift δ r) = G.wire w.1 x r
    rcases Finset.mem_union.mp w.2 with hw | hw
    · have hmem : κ w.1 ∈ K := Finset.mem_image_of_mem _ hw
      rw [hg, hg]
      rcases hκ : κ w.1 with (i | i) | a <;> rw [hκ] at hmem
      · have : i ∈ K.toLeft.toLeft := by simpa using hmem
        simp only [hx 0 i (Finset.mem_union_left _ this)]
      · have : i ∈ K.toLeft.toRight := by simpa using hmem
        simp only [out i (Finset.mem_union_right _ this)]
      · have ha : a ∈ K.toRight := by simpa using hmem
        have e := h.rand_xor a r δ
        rw [hU a ha, Refresh4.xor_zero_word] at e
        exact congrArg (g w.1) e
    · obtain ⟨⟨l, i⟩, hi, e⟩ := Finset.mem_image.mp hw
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      simp only at e
      rw [← e, h.output, h.output]
      exact out i (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) r

/-- For at most five shares, it is sufficient to examine the masks alone, and the masks together
with one word `L a r`. -/
theorem masksIndependent_of_le_five {t : Fin n → (Fin m → BitVec k) → BitVec k}
    {L : A → (Fin m → BitVec k) → BitVec k} (hn : n ≤ 5)
    (mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r')
    (rand_xor : ∀ a r r', L a (fun q => r q ^^^ r' q) = L a r ^^^ L a r')
    (h0 : ∀ O : Finset (Fin n), O.card ≤ n - 1 → ∀ d : Fin n → BitVec k,
      ∃ δ, ∀ i ∈ O, t i δ = d i)
    (h1 : ∀ (a : A) (O : Finset (Fin n)), O.card ≤ n - 2 → ∃ T ⊆ O, T.card ≤ 1 ∧
      ∀ d : Fin n → BitVec k, (∀ i ∈ T, d i = 0) → ∃ δ, L a δ = 0 ∧ ∀ i ∈ O, t i δ = d i) :
    MasksIndependent t L (n - 1) := by
  classical
  have t0 : ∀ i, t i (fun _ => 0) = 0 := fun i => by
    have h := mask_xor i (fun _ => 0) (fun _ => 0)
    simp only [BitVec.xor_self] at h
    exact h
  have l0 : ∀ a, L a (fun _ => 0) = 0 := fun a => by
    have h := rand_xor a (fun _ => 0) (fun _ => 0)
    simp only [BitVec.xor_self] at h
    exact h
  intro U O hUO
  rcases Nat.lt_or_ge U.card O.card with hlt | hge
  · rcases Nat.eq_zero_or_pos U.card with h | h
    · obtain rfl := Finset.card_eq_zero.mp h
      refine ⟨∅, Finset.empty_subset _, le_rfl, fun d _ => ?_⟩
      obtain ⟨δ, hδ⟩ := h0 O (by omega) d
      exact ⟨δ, by simp, hδ⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
      obtain ⟨T, hT, hc, hd⟩ := h1 a O (by simp at hUO; omega)
      refine ⟨T, hT, by simpa using hc, fun d hdT => ?_⟩
      obtain ⟨δ, ha, hO⟩ := hd d hdT
      exact ⟨δ, by simpa using ha, hO⟩
  · refine ⟨O, Finset.Subset.refl _, hge, fun d hd => ⟨fun _ => 0, fun a _ => l0 a, ?_⟩⟩
    exact fun i hi => (t0 i).trans (hd i hi).symm

/-- It is sufficient to change one mask at a time. -/
theorem exists_shift_of_single {t : Fin n → (Fin m → BitVec k) → BitVec k}
    {l : (Fin m → BitVec k) → BitVec k}
    (mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r')
    (rand_xor : ∀ r r', l (fun q => r q ^^^ r' q) = l r ^^^ l r')
    (O T : Finset (Fin n))
    (h : ∀ j ∈ O, j ∉ T → ∀ v : BitVec k,
      ∃ δ, l δ = 0 ∧ ∀ i ∈ O, t i δ = if i = j then v else 0)
    (d : Fin n → BitVec k) (hd : ∀ i ∈ T, d i = 0) :
    ∃ δ, l δ = 0 ∧ ∀ i ∈ O, t i δ = d i := by
  classical
  have t0 : ∀ i, t i (fun _ => 0) = 0 := fun i => by
    have h := mask_xor i (fun _ => 0) (fun _ => 0)
    simp only [BitVec.xor_self] at h
    exact h
  have l0 : l (fun _ => 0) = 0 := by
    have h := rand_xor (fun _ => 0) (fun _ => 0)
    simp only [BitVec.xor_self] at h
    exact h
  have step : ∀ s : Finset (Fin n), s ⊆ O \ T →
      ∃ δ, l δ = 0 ∧ ∀ i ∈ O, t i δ = if i ∈ s then d i else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, l0, fun i _ => t0 i⟩
    | insert j s hj ih =>
      intro hs
      obtain ⟨δ, hl, hδ⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have hjO := Finset.mem_sdiff.mp (hs (Finset.mem_insert_self j s))
      obtain ⟨δ', hl', hδ'⟩ := h j hjO.1 hjO.2 (d j)
      refine ⟨fun q => δ q ^^^ δ' q, by rw [rand_xor, hl, hl', Refresh4.xor_zero_word], fun i hi => ?_⟩
      rw [mask_xor, hδ i hi, hδ' i hi]
      by_cases e : i = j
      · subst e
        simp [hj]
      · simp [e]
  obtain ⟨δ, hl, hδ⟩ := step (O \ T) (Finset.Subset.refl _)
  refine ⟨δ, hl, fun i hi => ?_⟩
  rw [hδ i hi]
  by_cases hT : i ∈ T
  · simp [hT, hd i hT]
  · simp [hi, hT]

end Masking
