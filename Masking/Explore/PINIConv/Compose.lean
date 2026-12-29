/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Seq
public import Masking.Security.MixedPINI.Conversions

/-!
# Composition through a single intermediate sharing

With independent tapes, a `t`-SNI gadget before a `t`-NI gadget gives a `t`-SNI
gadget through one intermediate sharing.
`Masking.IsNI.comp_isSNI_tight` bounds the requests when the second probe set includes outputs.
`MaskingTest.Review.X2.ni_after_sni` derives the rule for types in `Type`.
Together with `Masking.IsSNI.comp_isNI`, the rule covers an SNI refresh before or after an NI
conversion through one intermediate sharing. For one input sharing, at most one
output sharing and `n` shares throughout, `(n - 1)`-SNI gives PINI for each order
(`Masking.IsSNI.isPINI_each_order`).

The circuit rules assume `c₁.WellFormed` and `ReadsRands c₂`.
The result is a `MaskedCircuit`. Gate counts and random word counts add.

## Main statements

* `Masking.PINIConv.isSNI_comp_of_isNI_of_isSNI` covers arbitrary universes.
  The second gadget needs at most `|P₂| + |O|` shares of the single intermediate sharing.
  The first gadget can simulate them with its own probes using at most `|P₁|` shares per input.
* `Masking.PINIConv.seqCircuit_isSNI_of_refresh_before`,
  `Masking.PINIConv.seqCircuit_isSNI_of_refresh_after`: the two rules for circuits.
* `Masking.PINIConv.seqCircuit_isPINI_of_refresh_before`,
  `Masking.PINIConv.seqCircuit_isPINI_of_refresh_after`: PINI for each order, for a circuit with
  one input sharing, one intermediate sharing, at most one output sharing
  and `n` shares throughout. Both premises use order `n - 1`.
* `Masking.PINIConv.seqCircuit_isSNI_one_of_uniformRefresh`: the first-order rule for a second
  circuit with probing security and a finite tuple of intermediate sharings.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

section Gadget

variable {ι κ μ : Type*} {nI nM nO n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]

/-- **A `t`-NI gadget after a `t`-SNI gadget is `t`-SNI**, through one intermediate sharing. The
second gadget `G₂` needs at most `|P₂| + |O|` shares of the intermediate sharing. The first gadget
`G₁` simulates these shares and its own probes `P₁` from at most `|P₁|` shares of each input. -/
theorem isSNI_comp_of_isNI_of_isSNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsSNI G₁ t) :
    IsSNI (G₂.comp G₁) t := by
  intro P O hP
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hQ : (P.toRight ∪ G₂.outWires O).card ≤ P.toRight.card + O.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (G₂.card_outWires_le O) _)
  obtain ⟨T, hT, hs⟩ := h₂ (P.toRight ∪ G₂.outWires O) (by omega)
  have hT' : ((Finset.univ : Finset κ) ×ˢ T default).card = (T default).card := by simp
  obtain ⟨S, hS, hs'⟩ := h₁ P.toLeft (Finset.univ ×ˢ T default) (by have := hT default; omega)
  refine ⟨S, fun i => (hS i).trans Finset.card_toLeft_le, ?_⟩
  refine hs'.comp_obs hs ?_ Finset.subset_union_left Finset.subset_union_left ?_
  · intro k j hj
    obtain rfl : k = default := Subsingleton.elim _ _
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(default, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.inr_mem_disjSum.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

/-- An SNI refresh followed by an NI conversion gives PINI at each order.
Both premises use order `n - 1` and independent tapes. There is one input sharing,
one intermediate sharing, at most one output sharing and `n` shares throughout. -/
theorem isPINI_comp_of_isNI_of_isSNI [Unique ι] [Unique κ] [Fintype μ] [Subsingleton μ]
    {G₂ : Gadget κ μ n n V R₂ W₂} {G₁ : Gadget ι κ n n V R₁ W₁} (h₂ : IsNI G₂ (n - 1))
    (h₁ : IsSNI G₁ (n - 1)) (t : ℕ) : IsPINI (G₂.comp G₁) t :=
  (isSNI_comp_of_isNI_of_isSNI h₂ h₁).isPINI_each_order t

/-- An NI conversion followed by an SNI refresh gives PINI at each order.
Both premises use order `n - 1` and independent tapes. There is one input sharing,
one intermediate sharing, at most one output sharing and `n` shares throughout. -/
theorem isPINI_comp_of_isSNI_of_isNI [Unique ι] [Unique κ] [Fintype μ] [Subsingleton μ]
    {G₂ : Gadget κ μ n n V R₂ W₂} {G₁ : Gadget ι κ n n V R₁ W₁} (h₂ : IsSNI G₂ (n - 1))
    (h₁ : IsNI G₁ (n - 1)) (t : ℕ) : IsPINI (G₂.comp G₁) t :=
  (h₂.comp_isNI h₁).isPINI_each_order t

end Gadget

section Circuit

variable {σ : Signature.{0}} {ι κ μ : Type*} {nI nM nO n : ℕ} {V : Type*}
variable [Inhabited V] [Fintype V] [DecidableEq V] (I : Interpretation σ V)

/-- SNI followed by NI at the same order through one sharing gives SNI.
The circuits have independent tapes, `c₁.WellFormed` and `ReadsRands c₂`. -/
theorem seqCircuit_isSNI_of_refresh_before [Unique κ] {c₂ : MaskedCircuit σ κ μ nM nO}
    {c₁ : MaskedCircuit σ ι κ nI nM} {h : c₁.WellFormed} (hr : ReadsRands c₂) {t : ℕ}
    (h₂ : IsNI (c₂.toGadget I) t) (h₁ : IsSNI (c₁.toGadget I) t) :
    IsSNI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  seqCircuit_isSNI_of_comp I hr (isSNI_comp_of_isNI_of_isSNI h₂ h₁)

/-- NI followed by SNI at the same order through one sharing gives SNI.
The circuits have independent tapes, `c₁.WellFormed` and `ReadsRands c₂`. -/
theorem seqCircuit_isSNI_of_refresh_after [Unique κ] {c₂ : MaskedCircuit σ κ μ nM nO}
    {c₁ : MaskedCircuit σ ι κ nI nM} {h : c₁.WellFormed} (hr : ReadsRands c₂) {t : ℕ}
    (h₂ : IsSNI (c₂.toGadget I) t) (h₁ : IsNI (c₁.toGadget I) t) :
    IsSNI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  seqCircuit_isSNI_of_comp I hr (h₂.comp_isNI h₁)

/-- NI at a common order composes through one sharing with independent tapes,
`c₁.WellFormed` and `ReadsRands c₂`. -/
theorem seqCircuit_isNI [Unique κ] {c₂ : MaskedCircuit σ κ μ nM nO}
    {c₁ : MaskedCircuit σ ι κ nI nM} {h : c₁.WellFormed} (hr : ReadsRands c₂) {t : ℕ}
    (h₂ : IsNI (c₂.toGadget I) t) (h₁ : IsNI (c₁.toGadget I) t) :
    IsNI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  seqCircuit_isNI_of_comp I hr (h₂.comp h₁)

/-- An SNI refresh followed by an NI conversion at order `n - 1` gives PINI at each order.
Assume independent tapes, `c₁.WellFormed` and `ReadsRands c₂`. There is one input sharing,
one intermediate sharing, at most one output sharing and `n` shares throughout. -/
theorem seqCircuit_isPINI_of_refresh_before [Unique ι] [Unique κ] [Fintype μ] [Subsingleton μ]
    {c₂ : MaskedCircuit σ κ μ n n} {c₁ : MaskedCircuit σ ι κ n n} {h : c₁.WellFormed}
    (hr : ReadsRands c₂) (h₂ : IsNI (c₂.toGadget I) (n - 1))
    (h₁ : IsSNI (c₁.toGadget I) (n - 1)) (t : ℕ) :
    IsPINI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  (seqCircuit_isSNI_of_refresh_before I hr h₂ h₁).isPINI_each_order t

/-- An NI conversion followed by an SNI refresh at order `n - 1` gives PINI at each order.
Assume independent tapes, `c₁.WellFormed` and `ReadsRands c₂`. There is one input sharing,
one intermediate sharing, at most one output sharing and `n` shares throughout. -/
theorem seqCircuit_isPINI_of_refresh_after [Unique ι] [Unique κ] [Fintype μ] [Subsingleton μ]
    {c₂ : MaskedCircuit σ κ μ n n} {c₁ : MaskedCircuit σ ι κ n n} {h : c₁.WellFormed}
    (hr : ReadsRands c₂) (h₂ : IsSNI (c₂.toGadget I) (n - 1))
    (h₁ : IsNI (c₁.toGadget I) (n - 1)) (t : ℕ) :
    IsPINI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  (seqCircuit_isSNI_of_refresh_after I hr h₂ h₁).isPINI_each_order t

/-- Assume independent tapes, `c₁.WellFormed` and `ReadsRands c₂`. The first circuit is
1-NI. For each fixed input its output has the joint law of a finite tuple of independent
uniform sharings for a surjective encoding. The second circuit has first-order probing
security for this encoding. Then the composed circuit is 1-SNI. -/
theorem seqCircuit_isSNI_one_of_uniformRefresh [Fintype κ] [DecidableEq κ]
    {c₂ : MaskedCircuit σ κ μ nM nO} {c₁ : MaskedCircuit σ ι κ nI nM} {h : c₁.WellFormed}
    (hr : ReadsRands c₂) {enc : Encoding nM V} (h₂ : IsProbingSecure (c₂.toGadget I) enc 1)
    (h₁ : IsNI (c₁.toGadget I) 1) (henc : enc.IsSurjective)
    (hu : ∀ x : ι → Fin nI → V, ∃ s : κ → V, SameDist ((c₁.toGadget I).output x)
      (fun y : (i : κ) → enc.Sharing (s i) => fun i => (y i).1)) :
    IsSNI ((seqCircuit c₂ c₁ h).toGadget I) 1 :=
  seqCircuit_isSNI_of_comp I hr (h₂.isSNI_one_of_uniform_refresh h₁ henc hu)

end Circuit

end Masking.PINIConv
