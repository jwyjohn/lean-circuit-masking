/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Notions

/-!
# Relations between the robust notions

## Main statements

With the trivial extension map `fun w => {w}`, each robust notion is the standard notion:

* `Masking.isRobustProbingSecure_singleton_iff`, `Masking.isRobustNI_singleton_iff`,
  `Masking.isRobustSNI_singleton_iff`, `Masking.isRobustPINI_singleton_iff`.

A change of the extension map:

* `Masking.IsRobustNI.of_determines` and the related statements: if each extended probe for `ext`
  determines the extended probe for `ext'`, the notion for `ext` gives the notion for `ext'`.
* `Masking.IsRobustNI.mono_ext` and the related statements: the special case `ext' w ⊆ ext w`.
* `Masking.IsRobustNI.isNI` and the related statements: a robust notion gives the standard notion
  when each extended probe determines the value of its wire. The condition `w ∈ ext w` is
  sufficient (`Masking.Gadget.isExtension_of_mem`).

Implications between the robust notions:

* `Masking.IsRobustSNI.isRobustNI`, `Masking.IsRobustPINI.isRobustNI`,
  `Masking.IsRobustNI.isRobustProbingSecure`.

A change of the order:

* `Masking.IsRobustNI.mono` and the related statements: each notion is monotone in the order.
* `Masking.IsRobustNI.all_orders`, `Masking.IsRobustPINI.all_orders`: for `n` shares, the order
  `n - 1` gives each order.

The order one:

* `Masking.isRobustProbingSecure_one_iff`, `Masking.isRobustNI_one_iff`: the notion is equivalent
  to a condition on each extended probe separately.
* `Masking.isRobustSNI_one_iff`: there is one more condition for each output share separately.
* `Masking.isRobustPINI_one_iff`: there is one more condition for each share index `j`. This
  condition is about the joint observation of all output shares with the index `j`.

These conditions are decidable without an enumeration of all sets of wires.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}
variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-! ### The trivial extension map -/

/-- With the trivial extension map, robust probing security is probing security. -/
theorem isRobustProbingSecure_singleton_iff [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} :
    IsRobustProbingSecure G (fun w => {w}) enc t ↔ IsProbingSecure G enc t := by
  have h (P : Finset W) : P.biUnion (fun w => ({w} : Finset W)) = P :=
    Finset.biUnion_singleton_eq_self
  constructor
  · intro hG P hP s s'
    have hd := hG P hP s s'
    rwa [h P] at hd
  · intro hG P hP s s'
    rw [h P]
    exact hG P hP s s'

/-- With the trivial extension map, robust non-interference is non-interference. -/
theorem isRobustNI_singleton_iff {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsRobustNI G (fun w => {w}) t ↔ IsNI G t := by
  have h (P : Finset W) : P.biUnion (fun w => ({w} : Finset W)) = P :=
    Finset.biUnion_singleton_eq_self
  constructor
  · intro hG P hP
    obtain ⟨S, hS, hs⟩ := hG P hP
    rw [h P] at hs
    exact ⟨S, hS, hs⟩
  · intro hG P hP
    rw [h P]
    exact hG P hP

/-- With the trivial extension map, robust strong non-interference is strong
non-interference. -/
theorem isRobustSNI_singleton_iff {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsRobustSNI G (fun w => {w}) t ↔ IsSNI G t := by
  have h (P : Finset W) : P.biUnion (fun w => ({w} : Finset W)) = P :=
    Finset.biUnion_singleton_eq_self
  constructor
  · intro hG P O hP
    obtain ⟨S, hS, hs⟩ := hG P O hP
    rw [h] at hs
    exact ⟨S, hS, hs⟩
  · intro hG P O hP
    rw [h]
    exact hG P O hP

/-- With the trivial extension map, robust probe-isolating non-interference is probe-isolating
non-interference. -/
theorem isRobustPINI_singleton_iff [Fintype κ] {G : Gadget ι κ n n V R W} {t : ℕ} :
    IsRobustPINI G (fun w => {w}) t ↔ IsPINI G t := by
  have h (P : Finset W) : P.biUnion (fun w => ({w} : Finset W)) = P :=
    Finset.biUnion_singleton_eq_self
  constructor
  · intro hG P A hP
    obtain ⟨B, hB, hs⟩ := hG P A hP
    rw [h] at hs
    exact ⟨B, hB, hs⟩
  · intro hG P A hP
    rw [h]
    exact hG P A hP

/-! ### A change of the extension map -/

section Ext

variable {ext ext' : W → Finset W} {t t' : ℕ}

theorem IsRobustProbingSecure.of_determines [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustProbingSecure G ext enc t)
    (h : ∀ w, G.Determines (ext w) (ext' w)) : IsRobustProbingSecure G ext' enc t := by
  intro P hP s s'
  exact SameDist.of_determines
    (f := fun p : ((i : ι) → enc.Sharing (s i)) × R => (fun i => (p.1 i).1, p.2))
    (g := fun p : ((i : ι) → enc.Sharing (s' i)) × R => (fun i => (p.1 i).1, p.2))
    (hG P hP s s') (Gadget.Determines.biUnion h P)

theorem IsRobustNI.of_determines {G : Gadget ι κ nI nO V R W} (hG : IsRobustNI G ext t)
    (h : ∀ w, G.Determines (ext w) (ext' w)) : IsRobustNI G ext' t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := hG P hP
  exact ⟨S, hS, hs.of_determines (Gadget.Determines.biUnion h P)⟩

theorem IsRobustSNI.of_determines {G : Gadget ι κ nI nO V R W} (hG : IsRobustSNI G ext t)
    (h : ∀ w, G.Determines (ext w) (ext' w)) : IsRobustSNI G ext' t := by
  intro P O hP
  obtain ⟨S, hS, hs⟩ := hG P O hP
  exact ⟨S, hS, hs.of_determines (Gadget.Determines.biUnion h _)⟩

theorem IsRobustPINI.of_determines [Fintype κ] {G : Gadget ι κ n n V R W}
    (hG : IsRobustPINI G ext t) (h : ∀ w, G.Determines (ext w) (ext' w)) :
    IsRobustPINI G ext' t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := hG P A hP
  exact ⟨B, hB, hs.of_determines (Gadget.Determines.biUnion h _)⟩

/-- Smaller extended probes keep robust probing security. -/
theorem IsRobustProbingSecure.mono_ext [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustProbingSecure G ext enc t)
    (h : ∀ w, ext' w ⊆ ext w) : IsRobustProbingSecure G ext' enc t :=
  hG.of_determines fun w => Gadget.Determines.of_subset (h w)

/-- Smaller extended probes keep robust non-interference. -/
theorem IsRobustNI.mono_ext {G : Gadget ι κ nI nO V R W} (hG : IsRobustNI G ext t)
    (h : ∀ w, ext' w ⊆ ext w) : IsRobustNI G ext' t :=
  hG.of_determines fun w => Gadget.Determines.of_subset (h w)

/-- Smaller extended probes keep robust strong non-interference. -/
theorem IsRobustSNI.mono_ext {G : Gadget ι κ nI nO V R W} (hG : IsRobustSNI G ext t)
    (h : ∀ w, ext' w ⊆ ext w) : IsRobustSNI G ext' t :=
  hG.of_determines fun w => Gadget.Determines.of_subset (h w)

/-- Smaller extended probes keep robust probe-isolating non-interference. -/
theorem IsRobustPINI.mono_ext [Fintype κ] {G : Gadget ι κ n n V R W} (hG : IsRobustPINI G ext t)
    (h : ∀ w, ext' w ⊆ ext w) : IsRobustPINI G ext' t :=
  hG.of_determines fun w => Gadget.Determines.of_subset (h w)

/-- Robust probing security gives probing security, if each extended probe determines the value of
its wire (`G.IsExtension ext`). -/
theorem IsRobustProbingSecure.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustProbingSecure G ext enc t)
    (h : G.IsExtension ext) : IsProbingSecure G enc t :=
  isRobustProbingSecure_singleton_iff.mp (hG.of_determines h)

/-- Robust non-interference gives non-interference, if each extended probe determines the value of
its wire (`G.IsExtension ext`). -/
theorem IsRobustNI.isNI {G : Gadget ι κ nI nO V R W} (hG : IsRobustNI G ext t)
    (h : G.IsExtension ext) : IsNI G t :=
  isRobustNI_singleton_iff.mp (hG.of_determines h)

/-- Robust strong non-interference gives strong non-interference, if each extended probe determines
the value of its wire (`G.IsExtension ext`). -/
theorem IsRobustSNI.isSNI {G : Gadget ι κ nI nO V R W} (hG : IsRobustSNI G ext t)
    (h : G.IsExtension ext) : IsSNI G t :=
  isRobustSNI_singleton_iff.mp (hG.of_determines h)

/-- Robust probe-isolating non-interference gives probe-isolating non-interference, if each extended
probe determines the value of its wire (`G.IsExtension ext`). -/
theorem IsRobustPINI.isPINI [Fintype κ] {G : Gadget ι κ n n V R W} (hG : IsRobustPINI G ext t)
    (h : G.IsExtension ext) : IsPINI G t :=
  isRobustPINI_singleton_iff.mp (hG.of_determines h)

/-! ### Implications -/

/-- Robust strong non-interference gives robust non-interference. -/
theorem IsRobustSNI.isRobustNI {G : Gadget ι κ nI nO V R W} (hG : IsRobustSNI G ext t) :
    IsRobustNI G ext t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := hG P ∅ (by simpa)
  exact ⟨S, hS, hs.restrict_obs
    (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)⟩

/-- Robust probe-isolating non-interference gives robust non-interference. -/
theorem IsRobustPINI.isRobustNI [Fintype κ] {G : Gadget ι κ n n V R W}
    (hG : IsRobustPINI G ext t) : IsRobustNI G ext t := by
  intro P hP
  obtain ⟨B, hB, hs⟩ := hG P ∅ (by simpa)
  exact ⟨fun _ => ∅ ∪ B, fun _ => by simpa, hs.restrict_obs
    (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)⟩

/-- Robust non-interference and a private encoding give robust probing security. -/
theorem IsRobustNI.isRobustProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustNI G ext t)
    (henc : enc.IsPrivate t) : IsRobustProbingSecure G ext enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := hG P hP
  exact (hs.joint_sharing (fun i => (hS i).trans hP) henc s s').comp Prod.snd

/-- Robust strong non-interference and a private encoding give robust probing security. -/
theorem IsRobustSNI.isRobustProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustSNI G ext t)
    (henc : enc.IsPrivate t) : IsRobustProbingSecure G ext enc t :=
  hG.isRobustNI.isRobustProbingSecure henc

/-- Robust probe-isolating non-interference and a private encoding give robust probing
security. -/
theorem IsRobustPINI.isRobustProbingSecure [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V]
    {G : Gadget ι κ n n V R W} {enc : Encoding n V} (hG : IsRobustPINI G ext t)
    (henc : enc.IsPrivate t) : IsRobustProbingSecure G ext enc t :=
  hG.isRobustNI.isRobustProbingSecure henc

/-! ### A change of the order -/

theorem IsRobustProbingSecure.mono [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} (hG : IsRobustProbingSecure G ext enc t)
    (ht : t' ≤ t) : IsRobustProbingSecure G ext enc t' :=
  fun P hP => hG P (hP.trans ht)

theorem IsRobustNI.mono {G : Gadget ι κ nI nO V R W} (hG : IsRobustNI G ext t) (ht : t' ≤ t) :
    IsRobustNI G ext t' :=
  fun P hP => hG P (hP.trans ht)

theorem IsRobustSNI.mono {G : Gadget ι κ nI nO V R W} (hG : IsRobustSNI G ext t) (ht : t' ≤ t) :
    IsRobustSNI G ext t' :=
  fun P O hP => hG P O (hP.trans ht)

theorem IsRobustPINI.mono [Fintype κ] {G : Gadget ι κ n n V R W} (hG : IsRobustPINI G ext t)
    (ht : t' ≤ t) : IsRobustPINI G ext t' :=
  fun P A hP => hG P A (hP.trans ht)

/-- For `nI` input shares, robust `(nI - 1)`-non-interference gives robust `t`-non-interference
for each `t`: a simulator for `nI` or more probes can use all shares. -/
theorem IsRobustNI.all_orders {G : Gadget ι κ nI nO V R W} (hG : IsRobustNI G ext (nI - 1))
    (t : ℕ) : IsRobustNI G ext t := by
  intro P _
  by_cases hP : P.card ≤ nI - 1
  · exact hG P hP
  · exact ⟨fun _ => Finset.univ, fun _ => by rw [Finset.card_univ, Fintype.card_fin]; omega,
      simulatable_univ _⟩

/-- For `n` shares, robust `(n - 1)`-probe-isolating non-interference gives robust
`t`-probe-isolating non-interference for each `t`. Cassiers and Standaert use this fact in
footnote 4. -/
theorem IsRobustPINI.all_orders [Fintype κ] {G : Gadget ι κ n n V R W}
    (hG : IsRobustPINI G ext (n - 1)) (t : ℕ) : IsRobustPINI G ext t := by
  intro P A _
  by_cases hP : P.card + A.card ≤ n - 1
  · exact hG P A hP
  · refine ⟨Aᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
    · rw [Finset.union_compl]
      exact simulatable_univ _

end Ext

/-! ### The order one -/

section One

variable {ext : W → Finset W}

omit [DecidableEq W] in
/-- The empty observation is simulatable from each set of shares. -/
theorem simulatable_obs_empty (G : Gadget ι κ nI nO V R W) (S : ι → Finset (Fin nI)) :
    Simulatable (G.obs ∅) S :=
  simulatable_of_pointwise fun _ _ _ _ => funext fun w => absurd w.2 (Finset.notMem_empty _)

/-- Robust probing security for the order one is a condition on each extended probe. -/
theorem isRobustProbingSecure_one_iff [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} :
    IsRobustProbingSecure G ext enc 1 ↔ ∀ w, ∀ s s' : ι → V,
      SameDist
        (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.obs (ext w) (fun i => (p.1 i).1) p.2)
        (fun p : ((i : ι) → enc.Sharing (s' i)) × R =>
          G.obs (ext w) (fun i => (p.1 i).1) p.2) := by
  constructor
  · intro h w s s'
    have hw := h {w} (by simp) s s'
    rwa [Finset.singleton_biUnion] at hw
  · intro h P hP s s'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with h0 | h1
    · have he (x : ι → Fin nI → V) (r : R) (v : P.biUnion ext → V) :
          G.obs (P.biUnion ext) x r = v := by
        funext w
        obtain ⟨u, hu, _⟩ := Finset.mem_biUnion.mp w.2
        exact absurd (Finset.card_pos.mpr ⟨u, hu⟩) (by omega)
      intro v
      have hc (a : ι → V) : count (fun p : ((i : ι) → enc.Sharing (a i)) × R =>
          G.obs (P.biUnion ext) (fun i => (p.1 i).1) p.2) v =
            Fintype.card (((i : ι) → enc.Sharing (a i)) × R) :=
        congrArg Finset.card (Finset.filter_eq_self.mpr fun _ _ => he _ _ v)
      rw [hc s, hc s', Nat.mul_comm]
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.singleton_biUnion]
      exact h w s s'

/-- Robust non-interference for the order one is a condition on each extended probe. -/
theorem isRobustNI_one_iff {G : Gadget ι κ nI nO V R W} :
    IsRobustNI G ext 1 ↔ ∀ w, ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ 1) ∧ Simulatable (G.obs (ext w)) S := by
  constructor
  · intro h w
    have hw := h {w} (by simp)
    rwa [Finset.singleton_biUnion, Finset.card_singleton] at hw
  · intro h P hP
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.biUnion_empty]
      exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_obs_empty G _⟩
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.singleton_biUnion, Finset.card_singleton]
      exact h w

/-- Robust strong non-interference for the order one is equivalent to two conditions. The first
condition is about the extended probe on each wire. The second condition is about the extended
probe on each output share separately: its simulation must need no input shares. -/
theorem isRobustSNI_one_iff {G : Gadget ι κ nI nO V R W} :
    IsRobustSNI G ext 1 ↔
      (∀ w, ∃ S : ι → Finset (Fin nI),
        (∀ i, (S i).card ≤ 1) ∧ Simulatable (G.obs (ext w)) S) ∧
      ∀ k j, Simulatable (G.obs (ext (G.out k j))) (fun _ => ∅) := by
  constructor
  · intro h
    refine ⟨isRobustNI_one_iff.mp h.isRobustNI, fun k j => ?_⟩
    obtain ⟨S, hS, hs⟩ := h ∅ {(k, j)} (by simp)
    rw [Finset.empty_union, Gadget.outWires, Finset.image_singleton,
      Finset.singleton_biUnion] at hs
    rwa [show S = fun _ => ∅ from funext fun i => Finset.card_eq_zero.mp (by simpa using hS i)]
      at hs
  · rintro ⟨h, hout⟩ P O hP
    rcases Nat.eq_zero_or_pos O.card with h0 | h1
    · obtain ⟨S, hS, hs⟩ := isRobustNI_one_iff.mpr h P (by omega)
      rw [Finset.card_eq_zero.mp h0, Gadget.outWires, Finset.image_empty, Finset.union_empty]
      exact ⟨S, hS, hs⟩
    · obtain ⟨⟨k, j⟩, rfl⟩ := Finset.card_eq_one.mp (show O.card = 1 by omega)
      rw [Finset.card_eq_zero.mp (show P.card = 0 by omega), Gadget.outWires,
        Finset.image_singleton, Finset.empty_union, Finset.singleton_biUnion]
      exact ⟨fun _ => ∅, fun _ => le_rfl, hout k j⟩

/-- Robust probe-isolating non-interference for the order one is equivalent to two conditions. The
first condition is about the extended probe on each wire. The second condition is about each share
index `j`: the joint observation of the extended probes on all output shares with the index `j`
must need the input shares with the index `j` only. A condition on each output share separately is
not sufficient for a gadget with two or more output sharings. -/
theorem isRobustPINI_one_iff [Fintype κ] {G : Gadget ι κ n n V R W} :
    IsRobustPINI G ext 1 ↔
      (∀ w, ∃ B : Finset (Fin n), B.card ≤ 1 ∧ Simulatable (G.obs (ext w)) (fun _ => B)) ∧
      ∀ j, Simulatable (G.obs ((G.outWiresAt {j}).biUnion ext)) (fun _ => {j}) := by
  constructor
  · intro h
    constructor
    · intro w
      obtain ⟨B, hB, hs⟩ := h {w} ∅ (by simp)
      rw [Finset.empty_union, Gadget.outWiresAt, Finset.product_empty, Gadget.outWires,
        Finset.image_empty, Finset.union_empty, Finset.singleton_biUnion] at hs
      exact ⟨B, by simpa using hB, hs⟩
    · intro j
      obtain ⟨B, hB, hs⟩ := h ∅ {j} (by simp)
      rw [Finset.empty_union, Finset.card_eq_zero.mp (Nat.le_zero.mp hB),
        Finset.union_empty] at hs
      exact hs
  · rintro ⟨h, hout⟩ P A hP
    rcases Nat.eq_zero_or_pos A.card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Gadget.outWiresAt, Finset.product_empty, Gadget.outWires,
        Finset.image_empty, Finset.union_empty]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show P.card ≤ 1 by omega) with hp | hp
      · rw [Finset.card_eq_zero.mp hp, Finset.biUnion_empty]
        exact ⟨∅, Nat.zero_le _, simulatable_obs_empty G _⟩
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hp
        obtain ⟨B, hB, hs⟩ := h w
        rw [Finset.singleton_biUnion, Finset.card_singleton]
        exact ⟨B, hB, by rwa [Finset.empty_union]⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      rw [Finset.card_eq_zero.mp (show P.card = 0 by omega), Finset.empty_union]
      exact ⟨∅, le_rfl, by rw [Finset.union_empty]; exact hout j⟩

end One

end Masking
