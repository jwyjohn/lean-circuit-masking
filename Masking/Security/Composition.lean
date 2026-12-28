/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Mathlib.Data.Finset.Sum

/-!
# Composition theorems

This file states how the security notions behave under composition.
The two components satisfy their hypotheses at the same order. The product of their
finite tapes models independent randomness when both tapes are nonempty.
`Simulatable.comp_obs` and `Simulatable.par_obs` match tapes by bijections.

## Main statements

Sequential composition through one sharing (the type `κ` of the middle sharings has one
element):

* `Masking.IsNI.comp`: non-interference is closed under sequential composition.
* `Masking.IsSNI.comp_isNI`: an SNI gadget after an NI gadget gives an SNI gadget.
* `Masking.IsSNI.comp`: strong non-interference is closed under sequential composition.
* `Masking.IsNI.comp_isSNI_tight`: after an SNI stage followed by an NI stage, only
  probes on the first stage count towards the input-share bound.

Fan-out:

* `Masking.IsNI.comp_refresh`: a two-input NI gadget on `x` and an SNI transform of `x`
  gives NI. A refresh also needs a separate proof of secret preservation.

Probe-isolating non-interference is closed under each composition:

* `Masking.IsPINI.comp`: sequential composition through any finite number of sharings
  with a common share count at every interface.
* `Masking.IsPINI.par`: parallel composition on disjoint inputs.
* `Masking.IsPINI.mapInputs`, `Masking.IsPINI.comapOutputs`: fan-out and selection of
  whole sharings.

## References

* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {nI nM nO n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]

/-- Match the two random sources in order. The first match preserves all the shares
that the simulation of the second gadget needs. -/
theorem Simulatable.comp_obs {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {Q₁ : Finset W₁} {Q₂ : Finset W₂} {S : ι → Finset (Fin nI)} {T : κ → Finset (Fin nM)}
    (h₁ : Simulatable (G₁.obs Q₁) S) (h₂ : Simulatable (G₂.obs Q₂) T)
    (hm : ∀ k j, j ∈ T k → G₁.out k j ∈ Q₁)
    {P U : Finset (W₁ ⊕ W₂)} (hP₁ : P.toLeft ⊆ Q₁) (hP₂ : P.toRight ⊆ Q₂)
    (hU : U ⊆ Q₁.disjSum Q₂) : Simulatable ((G₂.comp G₁).obs (P ∪ U)) S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (h₁ x x' hx).exists_equiv
  have hmid (r : R₁) : AgreeOn T (G₁.output x r) (G₁.output x' (e r)) :=
    fun k j hj => (congrFun (he r) ⟨_, hm k j hj⟩).symm
  have hnext (r : R₁) := (h₂ _ _ (hmid r)).exists_equiv
  apply sameDist_of_equiv (e.prodShear fun r => (hnext r).choose)
  intro r
  funext w
  have hw := (Finset.union_subset (Finset.subset_disjSum.mpr ⟨hP₁, hP₂⟩) hU) w.property
  rcases w with ⟨w | w, _⟩
  · exact congrFun (he r.1) ⟨w, Finset.inl_mem_disjSum.mp hw⟩
  · exact congrFun ((hnext r.1).choose_spec r.2) ⟨w, Finset.inr_mem_disjSum.mp hw⟩

omit [Fintype R₁] [DecidableEq V] in
private theorem out_mem [Fintype κ] (G : Gadget ι κ nI nM V R₁ W₁)
    (A : Finset (Fin nM)) (k : κ) (j : Fin nM) (hj : j ∈ A) :
    G.out k j ∈ G.outWiresAt A :=
  Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_univ k, hj⟩, rfl⟩

omit [Fintype R₁] [Fintype R₂] [DecidableEq V] in
private theorem comp_out_subset {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} (O : Finset (μ × Fin nO))
    {Q₁ : Finset W₁} {Q₂ : Finset W₂} (h : G₂.outWires O ⊆ Q₂) :
    (G₂.comp G₁).outWires O ⊆ Q₁.disjSum Q₂ := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.inr_mem_disjSum.mpr (h (Finset.mem_image_of_mem _ hp))

/-! ### Sequential composition through one sharing -/

private theorem IsNI.comp_through_one [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₁ : IsNI G₁ t)
    (P : Finset (W₁ ⊕ W₂)) (hP : P.card ≤ t) {U : Finset (W₁ ⊕ W₂)}
    {Q₂ : Finset W₂} {T : κ → Finset (Fin nM)}
    (h₂ : Simulatable (G₂.obs Q₂) T) (hT : ∀ i, (T i).card ≤ P.toRight.card)
    (hQ : P.toRight ⊆ Q₂) (hU : ∀ Q₁ : Finset W₁, U ⊆ Q₁.disjSum Q₂) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧
      Simulatable ((G₂.comp G₁).obs (P ∪ U)) S := by
  have ha : (G₁.outWiresAt (T default)).card ≤ P.toRight.card := by
    exact (G₁.card_outWiresAt_le _).trans (by simpa using hT default)
  have hc : (P.toLeft ∪ G₁.outWiresAt (T default)).card ≤ P.card :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left ha _).trans_eq Finset.card_toLeft_add_card_toRight)
  obtain ⟨S, hS, hs⟩ := h₁ _ (hc.trans hP)
  refine ⟨S, fun i => (hS i).trans hc, hs.comp_obs h₂ ?_ Finset.subset_union_left hQ (hU _)⟩
  intro k j hj
  rw [Subsingleton.elim k default] at hj
  exact Finset.mem_union_right _ (out_mem _ _ _ _ hj)

/-- Non-interference is closed under sequential composition through one sharing. -/
theorem IsNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsNI G₁ t) : IsNI (G₂.comp G₁) t := by
  intro P hP
  obtain ⟨T, hT, hs⟩ := h₂ P.toRight (Finset.card_toRight_le.trans hP)
  obtain ⟨S, hS, hs'⟩ := h₁.comp_through_one P hP hs hT (Finset.Subset.refl _)
    (U := ∅) (fun _ => Finset.empty_subset _)
  exact ⟨S, hS, hs'.restrict_obs Finset.subset_union_left⟩

/-- An SNI gadget after an NI gadget through one intermediate sharing gives SNI. -/
theorem IsSNI.comp_isNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsNI G₁ t) :
    IsSNI (G₂.comp G₁) t := by
  intro P O hP
  obtain ⟨T, hT, hs⟩ := h₂ P.toRight O
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  exact h₁.comp_through_one P (by omega) hs hT Finset.subset_union_left
    (fun _ => comp_out_subset O Finset.subset_union_right)

/-- Strong non-interference is closed under sequential composition through one sharing. -/
theorem IsSNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsSNI G₁ t) : IsSNI (G₂.comp G₁) t := by
  exact h₂.comp_isNI h₁.isNI

/-- An NI gadget follows an SNI gadget through one sharing. The simulation covers probes
on both stages and uses at most `P₁.card` shares of each input. -/
theorem IsNI.comp_isSNI_tight [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsSNI G₁ t)
    (P₁ : Finset W₁) (P₂ : Finset W₂) (hP : P₁.card + P₂.card ≤ t) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P₁.card) ∧
      Simulatable ((G₂.comp G₁).obs (P₁.disjSum P₂)) S := by
  obtain ⟨T, hT, hs⟩ := h₂ P₂ (by omega)
  obtain ⟨S, hS, hs'⟩ := h₁ P₁ (Finset.univ ×ˢ T default)
    (by simpa using (Nat.add_le_add_left (hT default) _).trans hP)
  refine ⟨S, hS, ?_⟩
  rw [← Finset.union_empty (P₁.disjSum P₂)]
  refine hs'.comp_obs hs ?_ (by simp) (by simp) (Finset.empty_subset _)
  intro k j hj
  rw [Subsingleton.elim k default] at hj
  exact Finset.mem_union_right _ (out_mem _ _ _ _ hj)

/-! ### Parallel composition -/

section Par

variable {ι₁ ι₂ κ₁ κ₂ : Type*}

/-- Match the randomness of each component independently. -/
theorem Simulatable.par_obs {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {Q₁ : Finset W₁} {Q₂ : Finset W₂}
    {S₁ : ι₁ → Finset (Fin nI)} {S₂ : ι₂ → Finset (Fin nI)}
    (h₁ : Simulatable (G₁.obs Q₁) S₁) (h₂ : Simulatable (G₂.obs Q₂) S₂)
    {P U : Finset (W₁ ⊕ W₂)} (hP₁ : P.toLeft ⊆ Q₁) (hP₂ : P.toRight ⊆ Q₂)
    (hU : U ⊆ Q₁.disjSum Q₂) :
    Simulatable ((G₁.par G₂).obs (P ∪ U)) (Sum.elim S₁ S₂) := by
  intro x x' hx
  obtain ⟨e₁, he₁⟩ := (h₁ (x ∘ Sum.inl) (x' ∘ Sum.inl) fun i => hx (.inl i)).exists_equiv
  obtain ⟨e₂, he₂⟩ := (h₂ (x ∘ Sum.inr) (x' ∘ Sum.inr) fun i => hx (.inr i)).exists_equiv
  apply sameDist_of_equiv (e₁.prodCongr e₂)
  intro r
  funext w
  have hw := (Finset.union_subset (Finset.subset_disjSum.mpr ⟨hP₁, hP₂⟩) hU) w.property
  rcases w with ⟨w | w, _⟩
  · exact congrFun (he₁ r.1) ⟨w, Finset.inl_mem_disjSum.mp hw⟩
  · exact congrFun (he₂ r.2) ⟨w, Finset.inr_mem_disjSum.mp hw⟩

/-- Non-interference is closed under parallel composition. -/
theorem IsNI.par {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {t : ℕ}
    (h₁ : IsNI G₁ t) (h₂ : IsNI G₂ t) : IsNI (G₁.par G₂) t := by
  intro P hP
  obtain ⟨S₁, hS₁, hs₁⟩ := h₁ P.toLeft (Finset.card_toLeft_le.trans hP)
  obtain ⟨S₂, hS₂, hs₂⟩ := h₂ P.toRight (Finset.card_toRight_le.trans hP)
  refine ⟨Sum.elim S₁ S₂, ?_, ?_⟩
  · rintro (i | i)
    · exact (hS₁ i).trans Finset.card_toLeft_le
    · exact (hS₂ i).trans Finset.card_toRight_le
  · rw [← Finset.union_empty P]
    exact hs₁.par_obs hs₂ (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.empty_subset _)

/-- Strong non-interference is closed under parallel composition. -/
theorem IsSNI.par {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {t : ℕ}
    (h₁ : IsSNI G₁ t) (h₂ : IsSNI G₂ t) : IsSNI (G₁.par G₂) t := by
  intro P O hP
  let f := (Equiv.sumProdDistrib κ₁ κ₂ (Fin nO)).toEmbedding
  let D := O.map f
  have hD : D.card = O.card := Finset.card_map f
  obtain ⟨S₁, hS₁, hs₁⟩ := h₁ P.toLeft D.toLeft
    ((Nat.add_le_add Finset.card_toLeft_le (Finset.card_toLeft_le.trans_eq hD)).trans hP)
  obtain ⟨S₂, hS₂, hs₂⟩ := h₂ P.toRight D.toRight
    ((Nat.add_le_add Finset.card_toRight_le (Finset.card_toRight_le.trans_eq hD)).trans hP)
  refine ⟨Sum.elim S₁ S₂, ?_,
    hs₁.par_obs hs₂ Finset.subset_union_left Finset.subset_union_left ?_⟩
  · rintro (i | i)
    · exact (hS₁ i).trans Finset.card_toLeft_le
    · exact (hS₂ i).trans Finset.card_toRight_le
  · intro w hw
    obtain ⟨⟨k | k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    · have hm : (k, j) ∈ D.toLeft := Finset.mem_toLeft.mpr (Finset.mem_map_of_mem f hj)
      exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
    · have hm : (k, j) ∈ D.toRight := Finset.mem_toRight.mpr (Finset.mem_map_of_mem f hj)
      exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))

/-- Probe-isolating non-interference is closed under parallel composition. -/
theorem IsPINI.par [Fintype κ₁] [Fintype κ₂] {G₁ : Gadget ι₁ κ₁ n n V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ n n V R₂ W₂} {t : ℕ} (h₁ : IsPINI G₁ t) (h₂ : IsPINI G₂ t) :
    IsPINI (G₁.par G₂) t := by
  intro P A hP
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft A
    ((Nat.add_le_add_right Finset.card_toLeft_le _).trans hP)
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hB₁ hB₂).trans_eq Finset.card_toLeft_add_card_toRight), ?_⟩
  refine (hs₁.par_obs hs₂ Finset.subset_union_left Finset.subset_union_left ?_).mono ?_
  · intro w hw
    obtain ⟨⟨k | k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    · exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem G₁ A k j (Finset.mem_product.mp hj).2))
    · exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem G₂ A k j (Finset.mem_product.mp hj).2))
  · rintro (i | i)
    · exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
    · exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right

end Par

/-! ### Fan-out -/

/-- A two-input NI gadget receives `x` and the output of `Rf` on `x`. SNI of `Rf`
suffices for NI of the composition. Secret preservation is a separate refresh property. -/
theorem IsNI.comp_refresh
    {G : Gadget (Unit ⊕ Unit) κ n nO V R₂ W₂} {Rf : Gadget Unit Unit n n V R₁ W₁} {t : ℕ}
    (hG : IsNI G t) (hRf : IsSNI Rf t) :
    IsNI ((G.comp ((Gadget.wiring Unit n V).par Rf)).mapInputs fun _ => ()) t := by
  intro P hP
  obtain ⟨T, hT, hs⟩ := hG P.toRight (Finset.card_toRight_le.trans hP)
  let W := Gadget.wiring Unit n V
  let Q₁ := P.toLeft.toLeft ∪ W.outWiresAt (T (.inl ()))
  let Q₂ := P.toLeft.toRight ∪ Rf.outWiresAt (T (.inr ()))
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hd := Finset.card_toLeft_add_card_toRight (u := P.toLeft)
  have hw : Q₁.card ≤ P.toLeft.toLeft.card + P.toRight.card := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((W.card_outWiresAt_le _).trans (by simpa using hT (.inl ()))) _)
  obtain ⟨S₁, hS₁, hs₁⟩ := isNI_wiring (V := V) Q₁.card Q₁ le_rfl
  obtain ⟨S₂, hS₂, hs₂⟩ := hRf P.toLeft.toRight (Finset.univ ×ˢ T (.inr ()))
    (by simp; have := hT (.inr ()); omega)
  have hpar : Simulatable ((W.par Rf).obs (Q₁.disjSum Q₂)) (Sum.elim S₁ S₂) := by
    rw [← Finset.union_empty (Q₁.disjSum Q₂)]
    exact hs₁.par_obs hs₂ (by simp) (by rw [Finset.toRight_disjSum]; exact Finset.Subset.refl _)
      (Finset.empty_subset _)
  have hcomp : Simulatable ((G.comp (W.par Rf)).obs P) (Sum.elim S₁ S₂) := by
    rw [← Finset.union_empty P]
    refine hpar.comp_obs hs ?_ (Finset.subset_disjSum.mpr
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩)
      (Finset.Subset.refl _) (Finset.empty_subset _)
    rintro (⟨⟩ | ⟨⟩) j hj
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ (out_mem _ _ _ _ hj))
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ (out_mem _ _ _ _ hj))
  refine ⟨fun _ => S₁ () ∪ S₂ (), ?_, ?_⟩
  · intro _
    apply (Finset.card_union_le _ _).trans
    have := hS₁ ()
    have := hS₂ ()
    omega
  · intro x x' hx
    refine hcomp (fun _ => x ()) (fun _ => x' ()) ?_
    rintro (⟨⟩ | ⟨⟩) j hj
    · exact hx () j (Finset.mem_union_left _ hj)
    · exact hx () j (Finset.mem_union_right _ hj)

/-- Probe-isolating non-interference is closed under fan-out. -/
theorem IsPINI.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ n n V R₁ W₁} {t : ℕ}
    (h : IsPINI G t) (f : ι → ι') : IsPINI (G.mapInputs f) t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  exact ⟨B, hB, fun x x' hx => hs (x ∘ f) (x' ∘ f) (fun i => hx (f i))⟩

/-- A selection of the outputs keeps probe-isolating non-interference. -/
theorem IsPINI.comapOutputs {κ' : Type*} [Fintype κ] [Fintype κ'] {G : Gadget ι κ n n V R₁ W₁}
    {t : ℕ} (h : IsPINI G t) (f : κ' → κ) : IsPINI (G.comapOutputs f) t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  have he : (G.comapOutputs f).outWiresAt A ⊆ G.outWiresAt A := by
    intro w hw
    obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    exact out_mem _ _ (f k) j (Finset.mem_product.mp hj).2
  exact ⟨B, hB, hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _) he)⟩

/-! ### Probe-isolating non-interference -/

/-- PINI is closed under sequential composition through any finite number of sharings
with the same share count at each interface. -/
theorem IsPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h₂ : IsPINI G₂ t) (h₁ : IsPINI G₁ t) :
    IsPINI (G₂.comp G₁) t := by
  intro P A hP
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hu := Finset.card_union_le A B₂
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft (A ∪ B₂) (by omega)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans ((Nat.add_le_add hB₁ hB₂).trans_eq hc), ?_⟩
  refine (hs₁.comp_obs hs₂ (fun k j hj => Finset.mem_union_right _ (out_mem _ _ k j hj))
    Finset.subset_union_left Finset.subset_union_left
    (comp_out_subset _ Finset.subset_union_right)).mono ?_
  intro _ j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

end Masking
