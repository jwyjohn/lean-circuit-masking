/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.Network

/-!
# Composition of probe-isolating non-interfering gadgets

Each network of `t`-PINI gadgets is `t`-PINI. The theorem has no condition on the graph:
fan-out is permitted, and a gadget can have any number of inputs and outputs.
The statement has the form of Proposition 3 of Cassiers and Standaert.

## Main statements

* `Masking.IsPINI.append`: the step for one more gadget.
* `Masking.IsSNI.isPINI`: an SNI gadget with at most one input and at most one output is PINI.
* `Masking.Network.isPINI`: a network of `t`-PINI cells is `t`-PINI.
* `Masking.Network.isPINI_select`: the same statement for a selection of the outputs.

## References

* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

/-- Append a PINI gadget to a PINI gadget. The result is PINI. The connection `f` is arbitrary. -/
theorem IsPINI.append {ι κ α β : Type*} {n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
    [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    [Fintype κ] [Fintype β] {G₁ : Gadget ι κ n n V R₁ W₁} {G₂ : Gadget α β n n V R₂ W₂} {t : ℕ}
    (h₁ : IsPINI G₁ t) (h₂ : IsPINI G₂ t) (f : α → κ) : IsPINI (G₁.append G₂ f) t := by
  intro P A hP
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A (by omega)
  have hu := Finset.card_union_le A B₂
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft (A ∪ B₂) (by omega)
  have hb := Finset.card_union_le B₁ B₂
  refine ⟨B₁ ∪ B₂, by omega, (hs₁.append (f := f) hs₂ ?_ ?_ ?_).mono ?_⟩
  · intro b j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hj).2⟩
  · intro k j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_product.mp hj).2⟩
  · exact fun a j hj => Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩
  · intro _ j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto

/-- An SNI gadget with at most one input and at most one output is PINI for the same order.
Thus each SNI refresh with one output is a PINI cell. -/
theorem IsSNI.isPINI {ι κ : Type*} {n : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V]
    [DecidableEq W] [Subsingleton ι] [Fintype κ] [Subsingleton κ] {G : Gadget ι κ n n V R W}
    {t : ℕ} (h : IsSNI G t) : IsPINI G t := by
  intro P A hP
  have hk : Fintype.card κ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hO : ((Finset.univ : Finset κ) ×ˢ A).card ≤ A.card := by
    rw [Finset.card_product, Finset.card_univ]
    exact (Nat.mul_le_mul_right _ hk).trans_eq (Nat.one_mul _)
  obtain ⟨S, hS, hs⟩ := h P (Finset.univ ×ˢ A) (by omega)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨∅, Nat.zero_le _, hs.mono fun i => hι.elim i⟩
  · refine ⟨S i, hS i, hs.mono fun i' => ?_⟩
    rw [Subsingleton.elim i' i]
    exact Finset.subset_union_right

namespace Network

variable {V : Type} {n : ℕ} {ι κ μ : Type} [DecidableEq V] [DecidableEq ι]

/-- **PINI composition.** A network of `t`-PINI cells is `t`-PINI, for each graph.
All sharings of the network are outputs. -/
theorem isPINI [hκ : Fintype κ] (N : Network V n ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) : IsPINI N.toGadget t := by
  -- The induction changes `κ`. Thus the instance `hκ` must be a part of the induction statement.
  revert hκ
  induction N with
  | nil =>
    intro hκ
    exact isPINI_wiring t
  | @snoc κ N C f ih =>
    intro hκ
    obtain ⟨hN, hC⟩ := (forall_cells_snoc (p := fun D => D.IsPINI t)).mp h
    let : Fintype κ := Fintype.ofInjective (Sum.inl : κ → κ ⊕ C.Out) Sum.inl_injective
    rw [Subsingleton.elim hκ (instFintypeSum κ C.Out)]
    exact IsPINI.append (ih hN) hC f

/-- A network of `t`-PINI cells with a selection of the output sharings is `t`-PINI. -/
theorem isPINI_select [Fintype κ] [Fintype μ] (N : Network V n ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) (g : μ → κ) : IsPINI (N.select g) t :=
  (N.isPINI h).comapOutputs g

end Network

end Masking
