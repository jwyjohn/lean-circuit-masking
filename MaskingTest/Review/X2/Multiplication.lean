/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Complementary matrices and the randomness budget for multiplication
-/

namespace MaskingTest.Review.X2

open Masking

section Matrices

variable {I J F : Type} [Ring F] [Nontrivial F]

/-- If a row vanishes in the first matrix, each column of the second meets a one. -/
theorem cross_support (M N : I → J → F) (h : ∀ i j, M i j + N i j = 1) :
    (∀ i, ∃ j, M i j ≠ 0) ∨ (∀ j, ∃ i, N i j ≠ 0) := by
  by_cases hr : ∀ i, ∃ j, M i j ≠ 0
  · exact Or.inl hr
  push Not at hr
  obtain ⟨i, hi⟩ := hr
  right
  intro j
  refine ⟨i, ?_⟩
  have hj := h i j
  rw [hi, zero_add] at hj
  exact hj ▸ one_ne_zero

/-- Both cross conditions hold for a rectangular pair. -/
theorem both_cross (M N : I → J → F) (h : ∀ i j, M i j + N i j = 1) :
    ((∀ i, ∃ j, M i j ≠ 0) ∨ (∀ j, ∃ i, N i j ≠ 0)) ∧
    ((∀ j, ∃ i, M i j ≠ 0) ∨ (∀ i, ∃ j, N i j ≠ 0)) :=
  ⟨cross_support M N h, cross_support (flip M) (flip N) (fun j i => h i j)⟩

private def stripe (i _ : Fin 2) : ZMod 2 := if i = 0 then 1 else 0

example : (∀ i j, stripe i j + stripe (1-i) j = 1) ∧
    (∃ i, ∀ j, stripe i j = 0) ∧ (∃ i, ∀ j, stripe (1-i) j = 0) := by decide

end Matrices

section Budget

variable {d r : ℕ} {F W : Type} [Fintype F] [DecidableEq F] [DecidableEq W]

private abbrev Inputs (d : ℕ) (F : Type) := Fin 2 → Fin (d+1) → F

private theorem fixed_support
    (G : Gadget (Fin 2) (Fin 1) (d+1) (d+1) F (Fin r → F) W)
    (ni : IsNI G d) (readable : ∀ q, ∃ w, ∀ x ρ, G.wire w x ρ = ρ q)
    (A : Finset (Fin (d+1))) (hA : A.card + r ≤ d) :
    ∃ S : Fin 2 → Finset (Fin (d+1)), (∀ i, (S i).card ≤ d) ∧
      ∀ x y, AgreeOn S x y → ∀ ρ j, j ∈ A → G.output x ρ 0 j = G.output y ρ 0 j := by
  choose seed hseed using readable
  let P := A.image (G.out 0) ∪ Finset.univ.image seed
  have hp : P.card ≤ d := by
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    simpa using hA
  obtain ⟨S, hs, sim⟩ := ni P hp
  refine ⟨S, fun i => (hs i).trans hp, ?_⟩
  intro x y hxy ρ j hj
  obtain ⟨e, he⟩ := (sim x y hxy).exists_equiv
  have hρ : e ρ = ρ := by
    funext q
    have hm : seed q ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    simpa only [Gadget.obs, hseed] using congrFun (he ρ) ⟨_, hm⟩
  have hm : G.out 0 j ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
  have ho := congrFun (he ρ) ⟨_, hm⟩
  rw [hρ] at ho
  exact ho.symm

variable [Ring F] [Nontrivial F]

/-- A correct NI product of two additive sharings needs at least half the order
in random elements, rounded up. No polynomial form is required of the outputs. -/
theorem multiplication_budget
    (G : Gadget (Fin 2) (Fin 1) (d+1) (d+1) F (Fin r → F) W)
    (ok : Implements G (addEncoding (d+1) F) (addEncoding (d+1) F) (fun s _ => s 0 * s 1))
    (ni : IsNI G d) (readable : ∀ q, ∃ w, ∀ x ρ, G.wire w x ρ = ρ q) : (d+1)/2 ≤ r := by
  by_contra! small
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (show (d+1)/2 ≤ (Finset.univ : Finset (Fin (d+1))).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  let B := Finset.univ \ A
  have hB : B.card = d+1 - A.card := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨S, hs, hleft⟩ := fixed_support G ni readable A (by omega)
  obtain ⟨T, ht, hright⟩ := fixed_support G ni readable B (by omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S 0).card < Finset.univ.card by simpa using hs 0)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (T 1).card < Finset.univ.card by simpa using ht 1)
  let x (a b : F) : Inputs d F :=
    ![fun l => if l = i then a else 0, fun l => if l = j then b else 0]
  have left (a b : F) : AgreeOn S (x a b) (x 0 b) := by
    intro u l hl
    fin_cases u
    · have hne : l ≠ i := fun e => hi (e ▸ hl)
      simp [x, hne]
    · rfl
  have right (a b : F) : AgreeOn T (x a b) (x a 0) := by
    intro u l hl
    fin_cases u
    · rfl
    · have hne : l ≠ j := fun e => hj (e ▸ hl)
      simp [x, hne]
  let out (a b : F) := G.output (x a b) 0 0
  let f (a : F) := ∑ l ∈ B, out a 0 l
  let g (b : F) := ∑ l ∈ A, out 0 b l
  have decomp (a b : F) : f a + g b = a * b := by
    have E : f a = ∑ l ∈ B, out a b l :=
      Finset.sum_congr rfl fun l hl => (hright _ _ (right a b) 0 l hl).symm
    have H : g b = ∑ l ∈ A, out a b l :=
      Finset.sum_congr rfl fun l hl => (hleft _ _ (left a b) 0 l hl).symm
    rw [E, H, Finset.sum_sdiff (Finset.subset_univ A)]
    simpa [out, addEncoding, x] using ok (x a b) 0 0
  have const : f 1 = f 0 := add_right_cancel (b := g 0) (by simp [decomp])
  have bad := decomp 1 1
  rw [const, decomp, zero_mul, one_mul] at bad
  exact zero_ne_one bad

end Budget

end MaskingTest.Review.X2
