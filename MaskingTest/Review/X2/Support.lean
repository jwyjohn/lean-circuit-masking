/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Support of deterministic functions

The last example uses infinitely many rows. No finite program has this input layout.
-/

namespace MaskingTest.Review.X2.Support

open Masking

private def pair (x : Unit → Fin 3 → Bool) (_ : Unit) := x () 0 ^^ x () 1

#guard decide (∀ S : Unit → Finset (Fin 3),
  Simulatable pair S ↔ 0 ∈ S () ∧ 1 ∈ S ())

private abbrev Rows := ℕ → Fin 3 → Bool

private def eventuallyEqual (x : Rows) := ∃ N, ∀ i : ℕ, N ≤ i → x i 0 = x i 1

private theorem agree_tail {x y : Rows} {N : ℕ}
    (he : ∀ i, N ≤ i → x i 0 = y i 0 ∧ x i 1 = y i 1)
    (h : eventuallyEqual x) : eventuallyEqual y := by
  obtain ⟨M, hm⟩ := h
  refine ⟨max N M, ?_⟩
  intro i hi
  obtain ⟨a, b⟩ := he i (le_of_max_le_left hi)
  rw [← a, ← b, hm i (le_of_max_le_right hi)]

private abbrev Index := (ℕ × Fin 3) ⊕ Unit

open scoped Classical in
private noncomputable def rows : Gadget ℕ Empty 3 0 Bool Unit Index where
  wire
    | .inl p, x, _ => x p.1 p.2
    | .inr _, x, _ => decide (eventuallyEqual x)
  out := fun e => nomatch e

private theorem loose (P : Finset Index) (hp : P.card ≤ 2) :
    ∃ S : ℕ → Finset (Fin 3), (∀ i, (S i).card ≤ 2) ∧ Simulatable (rows.obs P) S := by
  let D := P.toLeft.image Prod.fst
  let S (i : ℕ) := if i ∈ D then P.toLeft.image Prod.snd else ({0, 1} : Finset (Fin 3))
  refine ⟨S, ?_, simulatable_of_pointwise ?_⟩
  · intro i
    unfold S
    split
    · exact Finset.card_image_le.trans (Finset.card_toLeft_le.trans hp)
    · decide
  · intro x y he r
    funext w
    rcases w with ⟨⟨i,j⟩ | u, hw⟩
    · have h := Finset.mem_toLeft.mpr hw
      have hi : i ∈ D := Finset.mem_image_of_mem Prod.fst h
      apply he i j
      rw [show S i = P.toLeft.image Prod.snd from ite_eq_left hi]
      exact Finset.mem_image_of_mem Prod.snd h
    · have tail (i : ℕ) (hi : D.sup id + 1 ≤ i) :
          x i 0 = y i 0 ∧ x i 1 = y i 1 := by
        have hd : i ∉ D := fun e => (Nat.not_succ_le_self _) (hi.trans (Finset.le_sup
          (f := id) e))
        exact ⟨he i 0 (by simp [S, hd]), he i 1 (by simp [S, hd])⟩
      have eq : eventuallyEqual x ↔ eventuallyEqual y :=
        ⟨agree_tail tail, agree_tail (N := D.sup id + 1)
          (fun i hi => ⟨(tail i hi).1.symm, (tail i hi).2.symm⟩)⟩
      simp [Gadget.obs, rows, eq]

private theorem no_singletons : ¬ IsNI rows 2 := by
  intro h
  obtain ⟨S, hs, sim⟩ := h {.inr ()} (by simp)
  have small (i) : (S i).card ≤ 1 := by simpa using hs i
  let x : Rows := fun _ _ => false
  let y : Rows := fun i j => if 0 ∈ S i then decide (j = 1) else decide (j = 0)
  have he : AgreeOn S x y := by
    intro i j hj
    by_cases h0 : 0 ∈ S i
    · have eq := Finset.card_le_one.mp (small i) j hj 0 h0
      simp [x, y, eq, h0]
    · have hne : j ≠ 0 := fun eq => h0 (eq ▸ hj)
      simp [x, y, h0, hne]
  have hx : eventuallyEqual x := ⟨0, fun _ _ => rfl⟩
  have hy : ¬ eventuallyEqual y := by
    rintro ⟨N, hn⟩
    specialize hn N le_rfl
    by_cases h0 : 0 ∈ S N <;> simp [y, h0] at hn
  obtain ⟨e, hobs⟩ := (sim x y he).exists_equiv
  have bad := congrFun (hobs ()) ⟨.inr (), Finset.mem_singleton_self _⟩
  simp [Gadget.obs, rows, hx, hy] at bad

/-- An infinite product admits a loose bound of two with all coordinate projections
available, while no support with one entry per row suffices. -/
theorem infinite_rows :
    ∃ G : Gadget ℕ Empty 3 0 Bool Unit ((ℕ × Fin 3) ⊕ Unit),
      (∀ i j, ∃ w, ∀ x r, G.wire w x r = x i j) ∧
      (∀ P : Finset ((ℕ × Fin 3) ⊕ Unit), P.card ≤ 2 → ∃ S : ℕ → Finset (Fin 3),
        (∀ i, (S i).card ≤ 2) ∧ Simulatable (G.obs P) S) ∧ ¬ IsNI G 2 :=
  ⟨rows, fun i j => ⟨.inl (i,j), fun _ _ => rfl⟩, loose, no_singletons⟩

end MaskingTest.Review.X2.Support
