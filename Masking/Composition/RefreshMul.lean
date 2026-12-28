/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.Network

/-!
# A PINI multiplication from two SNI gadgets

A two-input `t`-SNI gadget can fail PINI (see `Masking.iswMul_not_isPINI`). After a `t`-SNI
refresh of its first input, it is `t`-PINI. The refresh itself is `t`-PINI
(`Masking.IsSNI.isPINI`). The statement has the form of Proposition 5 of Cassiers and Standaert
(the "double-SNI" multiplication).

The theorem gives a PINI multiplication. Thus the PINI composition theorem applies to networks
with multiplications.

## The scope of the theorem

* The refresh is on the first input of the two-input gadget.
* The outputs are the outputs of the two-input gadget only. There is at most one output sharing
  (`Subsingleton κ`).
* The theorem has no hypothesis on the functions of the two gadgets. For the function of an
  instance, see `Masking.piniMulCell_implements`.

## Main statements

* `Masking.refreshMul`: the network with the two cells.
* `Masking.IsSNI.refresh_mul_isPINI`: the network is `t`-PINI.

## References

* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

variable {κ : Type} {V : Type} {n : ℕ} {R₁ R₂ W₁ W₂ : Type}
variable [Fintype κ] [Fintype R₁] [Fintype R₂] [Fintype W₁] [Fintype W₂]
variable [DecidableEq κ] [DecidableEq W₁] [DecidableEq W₂]

/-- The network that refreshes the first input with `Rf` and then applies the two-input gadget
`M`. The network inputs are the two inputs of `M`. -/
def refreshMul (Rf : Gadget (Fin 1) (Fin 1) n n V R₁ W₁) (M : Gadget (Fin 2) κ n n V R₂ W₂) :
    Network V n (Fin 2) ((Fin 2 ⊕ Fin 1) ⊕ κ) :=
  (Network.nil.snoc ⟨Fin 1, Fin 1, R₁, W₁, Rf⟩ fun _ => 0).snoc ⟨Fin 2, κ, R₂, W₂, M⟩
    fun a => if a = 0 then .inr 0 else .inl 1

/-- A two-input `t`-SNI gadget with at most one output, after a `t`-SNI refresh of its first input,
is `t`-PINI. The statement has the form of Proposition 5 of the source. The two-input gadget itself
can fail PINI (`Masking.iswMul_not_isPINI`). -/
theorem IsSNI.refresh_mul_isPINI [DecidableEq V] [Subsingleton κ]
    {Rf : Gadget (Fin 1) (Fin 1) n n V R₁ W₁}
    {M : Gadget (Fin 2) κ n n V R₂ W₂} {t : ℕ} (hR : IsSNI Rf t) (hM : IsSNI M t) :
    IsPINI ((refreshMul Rf M).select (Sum.inr : κ → _)) t := by
  intro P A hP
  change Finset (((Fin 2 × Fin n) ⊕ W₁) ⊕ W₂) at P
  replace hP : P.card + A.card ≤ t := hP
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hd := Finset.card_toLeft_add_card_toRight (u := P.toLeft)
  have hk : Fintype.card κ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hO : ((Finset.univ : Finset κ) ×ˢ A).card ≤ A.card := by
    rw [Finset.card_product, Finset.card_univ]
    exact (Nat.mul_le_mul_right _ hk).trans_eq (Nat.one_mul _)
  -- The simulation of the multiplication needs the shares `T 0` and `T 1`.
  obtain ⟨T, hT, hs⟩ := hM P.toRight (Finset.univ ×ˢ A) (by omega)
  have hT₀ := hT 0
  have hT₁ := hT 1
  -- The simulation of the refresh needs the shares `U 0`.
  have hR₀ : ((Finset.univ : Finset (Fin 1)) ×ˢ T 0).card = (T 0).card := by simp
  obtain ⟨U, hU, hr⟩ := hR P.toLeft.toRight (Finset.univ ×ˢ T 0) (by omega)
  have hU₀ := hU 0
  have hB : ((T 1 ∪ U 0) ∪ P.toLeft.toLeft.image Prod.snd).card ≤ P.card := by
    have h₁ := Finset.card_union_le (T 1 ∪ U 0) (P.toLeft.toLeft.image Prod.snd)
    have h₂ := Finset.card_union_le (T 1) (U 0)
    have h₃ : (P.toLeft.toLeft.image Prod.snd).card ≤ P.toLeft.toLeft.card :=
      Finset.card_image_le
    omega
  refine ⟨_, hB, ?_⟩
  let O₁ : Finset ((Fin 2 ⊕ Fin 1) × Fin n) :=
    (T 0).image (fun j => (.inr 0, j)) ∪ (T 1).image (fun j => (.inl 1, j))
  let O₀ : Finset (Fin 2 × Fin n) :=
    (T 1).image (fun j => (1, j)) ∪ (U 0).image (fun j => (0, j))
  let W := Gadget.wiring (Fin 2) n V
  have h₀ : Simulatable (W.obs (P.toLeft.toLeft ∪ W.outWires O₀))
      (fun _ => A ∪ ((T 1 ∪ U 0) ∪ P.toLeft.toLeft.image Prod.snd)) := by
    refine simulatable_of_pointwise fun x x' hx _ => funext fun w => ?_
    refine hx w.1.1 w.1.2 (Finset.mem_union_right _ ?_)
    rcases Finset.mem_union.mp w.2 with hw | hw
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    · obtain ⟨⟨i, j⟩, hj, hw⟩ := Finset.mem_image.mp hw
      rw [← hw]
      refine Finset.mem_union_left _ (Finset.mem_union.mpr ?_)
      rcases Finset.mem_union.mp hj with hj | hj <;>
        obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hj <;> cases he
      · exact .inl hj'
      · exact .inr hj'
  have h₁ := h₀.append (P := P.toLeft) (O := O₁) (f := fun _ => 0) hr
    (by
      intro b j hj
      rcases Finset.mem_union.mp hj with hj | hj <;>
        obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hj <;> cases he
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hj'⟩)
    (by
      intro k j hj
      rcases Finset.mem_union.mp hj with hj | hj <;>
        obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hj <;> cases he
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj'))
    (by
      intro a j hj
      rw [Subsingleton.elim a 0] at hj
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  have h₂ := h₁.append (P := P) (f := fun a : Fin 2 => if a = 0 then .inr 0 else .inl 1)
    (O := (Finset.univ : Finset κ).image Sum.inr ×ˢ A) hs
    (fun b j hj => Finset.mem_product.mpr
      ⟨Finset.mem_univ _, (Finset.mem_product.mp hj).2⟩)
    (by
      intro k j hj
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp (Finset.mem_product.mp hj).1
      cases he)
    (by
      intro a j hj
      match a with
      | 0 => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
      | 1 => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  refine h₂.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _) ?_)
  intro w hw
  obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_image.mpr ⟨(.inr k, j), Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), (Finset.mem_product.mp hj).2⟩, rfl⟩

end Masking
