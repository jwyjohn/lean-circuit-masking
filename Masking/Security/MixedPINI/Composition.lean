/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Defs
public import Masking.Security.Composition

/-!
# Composition of PINI gadgets with different numbers of shares

The notion `Masking.IsPINIOn` is closed under sequential composition, parallel composition, fan-out,
and a selection of the outputs, as `Masking.IsPINI` is. In each composition the two gadgets use
independent randomness.

## Main statements

* `Masking.IsPINIOn.comp`: sequential composition through any number of sharings. The two gadgets
  have the same label function on the middle sharings. The labels can be arbitrary functions.
* `Masking.IsPINIOn.par`: parallel composition. The two gadgets have the same number of input shares,
  the same number of output shares, and the same two label functions. The labels can be arbitrary
  functions.
* `Masking.IsPINIOn.mapInputs`: fan-out.
* `Masking.IsPINIOn.comapOutputs`: selection of the outputs.
* `Masking.IsPINIOn.comp_isPINI`, `Masking.IsPINI.comp_isPINIOn`: composition with a gadget that
  is PINI in the usual sense. The label function of this gadget must be injective.

## Example

* `Masking.appendZero V n`: the gadget that adds a share with the value zero. It has `n` input
  shares and `n + 1` output shares.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {nI nM nO n : ℕ} {V R₁ R₂ W₁ W₂ D : Type*}
variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
variable [DecidableEq D]

omit [Fintype R₁] [DecidableEq V] in
private theorem out_mem [Fintype κ] (G : Gadget ι κ nI nM V R₁ W₁) {A : Finset (Fin nM)}
    (k : κ) {j : Fin nM} (hj : j ∈ A) : G.out k j ∈ G.outWiresAt A :=
  Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_univ k, hj⟩, rfl⟩

/-- The notion is closed under sequential composition through any number of sharings.
The two gadgets have the same labels on the middle sharings. -/
theorem IsPINIOn.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {dI : Fin nI → D} {dM : Fin nM → D} {dO : Fin nO → D}
    {t : ℕ} (h₂ : IsPINIOn G₂ dM dO t) (h₁ : IsPINIOn G₁ dI dM t) :
    IsPINIOn (G₂.comp G₁) dI dO t := by
  intro P A hP
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hu := Finset.card_union_le A B₂
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft (A ∪ B₂) (by omega)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans ((Nat.add_le_add hB₁ hB₂).trans_eq hc),
    (hs₁.comp_obs hs₂ (fun k j hj => Finset.mem_union_right _ (out_mem _ k hj))
      Finset.subset_union_left Finset.subset_union_left ?_).mono fun _ => sharesIn_mono dI ?_⟩
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · intro d hd
    simp only [Finset.mem_union] at hd ⊢
    tauto

/-- A PINI gadget after a gadget that changes the number of shares. The labels `d` of the PINI gadget
must be injective. -/
theorem IsPINI.comp_isPINIOn [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ nI n V R₁ W₁} {dI : Fin nI → D} {d : Fin n → D}
    (hd : Function.Injective d) {t : ℕ} (h₂ : IsPINI G₂ t) (h₁ : IsPINIOn G₁ dI d t) :
    IsPINIOn (G₂.comp G₁) dI d t :=
  ((isPINIOn_iff_isPINI hd).mpr h₂).comp h₁

/-- A gadget that changes the number of shares after a PINI gadget. The labels `d` of the PINI gadget
must be injective. -/
theorem IsPINIOn.comp_isPINI [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n nO V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {d : Fin n → D} {dO : Fin nO → D}
    (hd : Function.Injective d) {t : ℕ} (h₂ : IsPINIOn G₂ d dO t) (h₁ : IsPINI G₁ t) :
    IsPINIOn (G₂.comp G₁) d dO t :=
  h₂.comp ((isPINIOn_iff_isPINI hd).mpr h₁)

/-- The notion is closed under parallel composition. The two gadgets have the same numbers of input
shares and output shares, and the same label functions. -/
theorem IsPINIOn.par {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {dI : Fin nI → D}
    {dO : Fin nO → D} {t : ℕ} (h₁ : IsPINIOn G₁ dI dO t) (h₂ : IsPINIOn G₂ dI dO t) :
    IsPINIOn (G₁.par G₂) dI dO t := by
  intro P A hP
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft A
    ((Nat.add_le_add_right Finset.card_toLeft_le _).trans hP)
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hB₁ hB₂).trans_eq Finset.card_toLeft_add_card_toRight),
    (hs₁.par_obs hs₂ Finset.subset_union_left Finset.subset_union_left ?_).mono ?_⟩
  · intro w hw
    obtain ⟨⟨k | k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    · exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem G₁ k (Finset.mem_product.mp hj).2))
    · exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem G₂ k (Finset.mem_product.mp hj).2))
  · rintro (i | i)
    · exact sharesIn_mono dI
        (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
    · exact sharesIn_mono dI
        (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right)

/-- The notion is closed under fan-out. -/
theorem IsPINIOn.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ nI nO V R₁ W₁}
    {dI : Fin nI → D} {dO : Fin nO → D} {t : ℕ} (h : IsPINIOn G dI dO t) (f : ι → ι') :
    IsPINIOn (G.mapInputs f) dI dO t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  exact ⟨B, hB, fun x x' hx => hs (x ∘ f) (x' ∘ f) fun i => hx (f i)⟩

/-- A selection of the outputs keeps the notion. -/
theorem IsPINIOn.comapOutputs {κ' : Type*} [Fintype κ] [Fintype κ']
    {G : Gadget ι κ nI nO V R₁ W₁} {dI : Fin nI → D} {dO : Fin nO → D} {t : ℕ}
    (h : IsPINIOn G dI dO t) (f : κ' → κ) : IsPINIOn (G.comapOutputs f) dI dO t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  refine ⟨B, hB, hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _) ?_)⟩
  intro w hw
  obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
  exact out_mem G (f k) (Finset.mem_product.mp hj).2

/-! ### A gadget that adds a share -/

/-- The gadget that adds a share with the value zero. The wires are the output shares. -/
def appendZero (V : Type*) [Zero V] (n : ℕ) :
    Gadget (Fin 1) (Fin 1) n (n + 1) V Unit (Fin (n + 1)) where
  wire w x _ := (Fin.snoc (x 0) 0 : Fin (n + 1) → V) w
  out _ j := j

/-- The gadget `appendZero` keeps the Boolean secret. -/
theorem appendZero_implements (n k : ℕ) :
    Implements (appendZero (BitVec k) n) (xorEncoding n k) (xorEncoding (n + 1) k)
      (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  change xorSum (Fin.snoc (x 0) 0 : Fin (n + 1) → BitVec k) = xorSum (x 0)
  rw [xorSum_castSucc]
  simp

/-- The gadget `appendZero` has the notion for each order. The new share has its own domain. -/
theorem appendZero_isPINIOn (V : Type*) [Zero V] [DecidableEq V] (n t : ℕ) :
    IsPINIOn (appendZero V n) Fin.castSucc id t := by
  refine isPINIOn_of_domain_local _ _ _ id (fun w x x' h _ => ?_) (fun _ _ => rfl) t
  change (Fin.snoc (x 0) 0 : Fin (n + 1) → V) w = (Fin.snoc (x' 0) 0 : Fin (n + 1) → V) w
  cases w using Fin.lastCases with
  | last => simp
  | cast j => simpa using h 0 j rfl

end Masking
