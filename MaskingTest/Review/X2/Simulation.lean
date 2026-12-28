/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Simulation on the product of the share spaces
-/

namespace MaskingTest.Review.X2

open Masking

variable {ι κ V Ω R W : Type} {n m t : ℕ} [Fintype R] [DecidableEq Ω]

/-- A hybrid input gives the intersection property. The two counts use the same space. -/
theorem intersection {obs : (ι → Fin n → V) → R → Ω} {S T : ι → Finset (Fin n)}
    (hs : Simulatable obs S) (ht : Simulatable obs T) :
    Simulatable obs (fun i => S i ∩ T i) := by
  intro x y h v
  let z (i : ι) (j : Fin n) := if j ∈ S i then x i j else y i j
  have hx : AgreeOn S x z := by intro i j hj; simp [z, hj]
  have hy : AgreeOn T z y := by
    intro i j hj
    by_cases e : j ∈ S i
    · simpa [z, e] using h i j (Finset.mem_inter.mpr ⟨e, hj⟩)
    · simp [z, e]
  exact (hs x z hx v).trans (ht z y hy v)

private abbrev Diagonal := (boolEncoding 2).Sharing false

example : ∀ x y : Diagonal, x.val 1 = y.val 1 → x.val 0 = y.val 0 := by decide
example : ∃ x y : Diagonal, x.val 0 ≠ y.val 0 := by decide

/-- Finitely many input positions give a least family of index sets. -/
theorem least_support [Fintype ι] (obs : (ι → Fin n → V) → R → Ω) :
    ∃ S, Simulatable obs S ∧ ∀ T, Simulatable obs T → ∀ i, S i ⊆ T i := by
  classical
  have aux (F : Finset (ι → Finset (Fin n))) :
      ∃ S, Simulatable obs S ∧ ∀ T ∈ F, Simulatable obs T → ∀ i, S i ⊆ T i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨_, simulatable_univ obs, by simp⟩
    | @insert U F _ ih =>
      obtain ⟨S, hs, hmin⟩ := ih
      by_cases hu : Simulatable obs U
      · refine ⟨_, intersection hs hu, ?_⟩
        intro T hT h i
        rcases Finset.mem_insert.mp hT with rfl | hT
        · exact Finset.inter_subset_right
        · exact Finset.inter_subset_left.trans (hmin T hT h i)
      · refine ⟨S, hs, ?_⟩
        intro T hT h
        rcases Finset.mem_insert.mp hT with rfl | hT
        · contradiction
        · exact hmin T hT h
  simpa using aux Finset.univ

variable [DecidableEq V]

private theorem contains_share [Nonempty R] [Nontrivial V]
    {G : Gadget ι κ n m V R W} {P : Finset W} {S : ι → Finset (Fin n)}
    (hs : Simulatable (G.obs P) S) {w : W} (hw : w ∈ P)
    (i : ι) (j : Fin n) (val : ∀ x r, G.wire w x r = x i j) : j ∈ S i := by
  classical
  by_contra h
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let x (_ : ι) (_ : Fin n) := a
  let y (u : ι) (v : Fin n) := if u = i ∧ v = j then b else a
  have he : AgreeOn S x y := by
    intro u v hv
    have hne : ¬ (u = i ∧ v = j) := by
      rintro ⟨rfl, rfl⟩
      contradiction
    simp [x, y, hne]
  obtain ⟨e, eq⟩ := (hs x y he).exists_equiv
  obtain ⟨r⟩ := ‹Nonempty R›
  have hv := congrFun (eq r) ⟨w, hw⟩
  exact hab (by simpa [Gadget.obs, val, x, y] using hv.symm)

variable [DecidableEq W]

/-- Tighten the per-input budget when every share occurs as a wire. -/
theorem tight_of_loose [Fintype ι] (G : Gadget ι κ n m V R W) (ht : t < n)
    (input : ∀ i j, ∃ w, ∀ x r, G.wire w x r = x i j)
    (loose : ∀ P : Finset W, P.card ≤ t →
      ∃ S, (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S) : IsNI G t := by
  classical
  intro P hp
  cases isEmpty_or_nonempty R with
  | inl h =>
    exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise
      (fun _ _ _ r => isEmptyElim r)⟩
  | inr h =>
    cases subsingleton_or_nontrivial V with
    | inl hv =>
      exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise
        (fun _ _ _ _ => Subsingleton.elim _ _)⟩
    | inr hv =>
      obtain ⟨S, hs, hmin⟩ := least_support (G.obs P)
      refine ⟨S, ?_, hs⟩
      intro i
      obtain ⟨U, hu, su⟩ := loose P hp
      have hsi := (Finset.card_le_card (hmin U su i)).trans (hu i)
      by_contra! hbig
      have hfree : t + 1 - (S i).card ≤ (Finset.univ \ S i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨D, hd, hcard⟩ := Finset.exists_subset_card_eq hfree
      choose w hw using input i
      have budget : (P ∪ D.image w).card ≤ t := by
        have bound := Finset.card_union_le P (D.image w)
        have lim : (D.image w).card ≤ D.card := Finset.card_image_le
        omega
      obtain ⟨T, ht', st⟩ := loose _ budget
      have hsub : S i ⊆ T i := hmin T (st.restrict_obs Finset.subset_union_left) i
      have hd' : D ⊆ T i := fun j hj =>
        contains_share st (Finset.mem_union_right _ (Finset.mem_image_of_mem w hj)) i j (hw j)
      have both := (Finset.card_le_card (Finset.union_subset hsub hd')).trans (ht' i)
      have disj : Disjoint (S i) D :=
        Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp (hd hb)).2 ha
      rw [Finset.card_union_of_disjoint disj] at both
      omega

/-- A PINI budget that reaches all indices can always simulate from the full input. -/
theorem all_orders [Fintype κ] {G : Gadget ι κ n n V R W}
    (h : IsPINI G (n - 1)) (t : ℕ) : IsPINI G t := by
  intro P A _
  by_cases hb : P.card + A.card ≤ n - 1
  · exact h P A hb
  · refine ⟨Finset.univ \ A, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      exact simulatable_univ _

end MaskingTest.Review.X2
