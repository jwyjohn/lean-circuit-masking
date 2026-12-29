/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecB2ACost
public import Masking.Explore.PINIConv.B2ACost
public import Masking.Explore.PINIConv.KSComparison
import Mathlib.Tactic.IntervalCases

/-!
# Comparisons with a chain of additions

A chain of nine or more additions pays for the quadratic upper bounds.
For shorter chains we expand the balanced recurrence at the given share
count. We keep the width and the number of rounds symbolic.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

/-- Lower bounds for the two costs of a chain with a common factor per addition. -/
structure Chain (n q g w : ℕ) : Prop where
  /-- A gate bound including the initial zero. -/
  gates : (n - 1) * (3 * q * n ^ 2) + 1 ≤ g
  /-- A tape bound including the input resharings. -/
  words : (n - 1) * (n + q * (n * (n - 1) / 2)) ≤ w

/-- A long chain dominates the quadratic upper bounds. -/
theorem Chain.large {n q g w : ℕ} (h : Chain n q g w) (hn : 10 ≤ n) :
    27 * q * n ^ 2 < g ∧ 4 * q * n ^ 2 < w := by
  constructor
  · apply lt_of_lt_of_le _ h.gates
    rw [show 27 * q * n ^ 2 = 9 * (3 * q * n ^ 2) by ring]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
  · apply lt_of_lt_of_le _ h.words
    have hs : 9 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have := pairs n
    have he := Nat.mul_le_mul_left q (show 4 * n ^ 2 ≤ 9 * (n * (n - 1) / 2) by omega)
    rw [Nat.mul_left_comm q 4, Nat.mul_left_comm q 9] at he
    rw [Nat.mul_assoc 4]
    exact lt_of_lt_of_le (show 4 * (q * n ^ 2) < 9 * (n + q * (n * (n - 1) / 2)) by omega)
      (Nat.mul_le_mul_right _ (by omega))

/-- Cost of the ripple chain, including the convention at width zero. -/
theorem ripple (n k : ℕ) :
    (cgvA2B n k).size = (n - 1) * (2 * n + 3 * n ^ 2 * max k 1) + 1 ∧
    (cgvA2B n k).randCount = (n - 1) * (n + max k 1 * (n * (n - 1) / 2)) := by
  rw [cgvA2B_size, cgvA2B_randCount]
  have hg : cgvA2BGates n k = cgvA2BGates n (max k 1) := by
    cases k with
    | zero => rfl
    | succ k => rw [max_eq_left (by omega)]
  have hw : cgvA2BRand n k = cgvA2BRand n (max k 1) := by
    cases k with
    | zero => rfl
    | succ k => rw [max_eq_left (by omega)]
  rw [hg, hw, cgvA2BGates_eq _ _ (by omega), cgvA2BRand_eq _ _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- Cost lower bounds for the ripple chain. -/
theorem ripple_chain (n k : ℕ) :
    Chain n (max k 1) (cgvA2B n k).size (cgvA2B n k).randCount := by
  rw [(ripple n k).1, (ripple n k).2, Nat.mul_right_comm 3]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _, le_rfl⟩

/-- Cost lower bounds for the prefix chain. -/
theorem prefix_chain (n k : ℕ) (hn : 2 ≤ n) :
    Chain n (2 * ksRounds k) (ksCgvA2B n k).size (ksCgvA2B n k).randCount := by
  rw [ksCgvA2B_size, ksCgvGates_eq, ksCgvA2B_randCount_eq]
  constructor
  · have := (add_bounds n k hn).1
    rw [← Nat.mul_assoc 3, show 3 * 2 = 6 by decide]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  · have := one_le_ksRounds k
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

private theorem prefix_small_gates (n k : ℕ) (hn : n < 10) :
    ((recA2B n k).size < (ksCgvA2B n k).size ↔ n ≠ 2) ∧
    ((recB2A n k).size < (ksB2A n k).size ↔ n ≤ 1 ∨ 4 ≤ n) := by
  rw [recA2B_size, recB2A_size, ksCgvA2B_size_eq, ksB2A_size_eq]
  interval_cases n <;>
    simp [recB2AGates, recA2BGates, treeSum, gates, ksAddGates_eq, ksB2ALayers] <;> omega

private theorem prefix_small_words (n k : ℕ) (hn : n < 10) :
    ((recA2B n k).randCount < (ksCgvA2B n k).randCount ↔ 3 ≤ n) ∧
    ((recB2A n k).randCount < (ksB2A n k).randCount ↔ 4 ≤ n) := by
  have := one_le_ksRounds k
  rw [recA2B_randCount, recB2A_randCount, ksCgvA2B_randCount_eq, ksB2A_randCount_eq]
  interval_cases n <;>
    simp [recB2ARand, recA2BRand, treeSum, words_eq, ksAddRand_eq _ _ (one_le_ksRounds k),
      ksB2ALayers] <;> omega

private theorem prefix_large (n k : ℕ) (hn : 10 ≤ n) :
    (recA2B n k).size < (ksCgvA2B n k).size ∧
    (recB2A n k).size < (ksB2A n k).size ∧
    (recA2B n k).randCount < (ksCgvA2B n k).randCount ∧
    (recB2A n k).randCount < (ksB2A n k).randCount := by
  obtain ⟨hg, hw⟩ := (prefix_chain n k (by omega)).large hn
  have g := gateBounds.upper n k
  have b := bGateBounds.upper n k
  have r := wordBounds.upper n k
  have s := bWordBounds.upper n k
  rw [Nat.mul_assoc 27, Nat.mul_assoc 2] at hg
  rw [Nat.mul_assoc 4, Nat.mul_assoc 2] at hw
  rw [Nat.mul_assoc] at g b r s
  have m : (ksCgvA2B n k).randCount ≤ (ksB2A n k).randCount := by
    rw [ksCgvA2B_randCount_eq, ksB2A_randCount_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [ksB2A_size_add]
  omega

private theorem width (k : ℕ) :
    k ≤ 1 ∧ ksRounds k = 1 ∨ 2 ≤ k ∧ 2 * ksRounds k ≤ k := by
  by_cases h : k ≤ 1
  · left
    refine ⟨h, ?_⟩
    rw [ksRounds, show k - 1 = 0 by omega]
    decide
  right
  refine ⟨by omega, ?_⟩
  by_cases hm : ksRounds k ≤ 1
  · omega
  have hp : 2 ^ (ksRounds k - 1) < k - 1 := by
    apply Nat.pow_lt_of_lt_clog
    unfold ksRounds at *
    omega
  have aux (j : ℕ) (hj : 1 ≤ j) : 2 * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have := aux (ksRounds k - 1) (by omega)
  omega

private theorem two_words (k : ℕ) : 3 * ksRounds k ≤ k ↔ k = 3 ∨ k = 9 ∨ 12 ≤ k := by
  by_cases hk : 12 ≤ k
  · refine iff_of_true ?_ (by omega)
    by_cases hm : ksRounds k ≤ 4
    · omega
    have hp : 2 ^ (ksRounds k - 1) < k - 1 := by
      apply Nat.pow_lt_of_lt_clog
      unfold ksRounds at *
      omega
    have aux (j : ℕ) (hj : 4 ≤ j) : 3 * j + 1 ≤ 2 ^ j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [pow_succ]; omega
    have := aux (ksRounds k - 1) (by omega)
    omega
  have small : ∀ i : Fin 12, 3 * ksRounds i.val ≤ i.val ↔
      i.val = 3 ∨ i.val = 9 ∨ 12 ≤ i.val := by decide
  exact small ⟨k, by omega⟩

private theorem ripple_large (n k : ℕ) (hn : 10 ≤ n) :
    (recA2B n k).size < (cgvA2B n k).size ∧ (recA2B n k).randCount < (cgvA2B n k).randCount := by
  obtain ⟨hg, hw⟩ := (ripple_chain n k).large hn
  have := width k
  exact ⟨(gateBounds.upper n k).trans_lt ((Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide) (by omega))).trans_lt hg),
    (wordBounds.upper n k).trans_lt ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))).trans_lt hw)⟩

end Rec

/-- The balanced prefix A2B costs fewer gates except at the two-share tie. -/
theorem recA2B_size_lt_ksCgvA2B_iff (n k : ℕ) :
    (recA2B n k).size < (ksCgvA2B n k).size ↔ n ≠ 2 := by
  by_cases h : n < 10
  · exact (Rec.prefix_small_gates n k h).1
  exact iff_of_true (Rec.prefix_large n k (by omega)).1 (by omega)

/-- The balanced prefix A2B saves random words from three shares on. -/
theorem recA2B_randCount_lt_ksCgvA2B_iff (n k : ℕ) :
    (recA2B n k).randCount < (ksCgvA2B n k).randCount ↔ 3 ≤ n := by
  by_cases h : n < 10
  · exact (Rec.prefix_small_words n k h).1
  exact iff_of_true (Rec.prefix_large n k (by omega)).2.2.1 (by omega)

/-- The balanced B2A saves gates on the leaves and from four shares on. -/
theorem recB2A_size_lt_ksB2A_iff (n k : ℕ) :
    (recB2A n k).size < (ksB2A n k).size ↔ n ≤ 1 ∨ 4 ≤ n := by
  by_cases h : n < 10
  · exact (Rec.prefix_small_gates n k h).2
  exact iff_of_true (Rec.prefix_large n k (by omega)).2.1 (by omega)

/-- The balanced B2A saves random words from four shares on. -/
theorem recB2A_randCount_lt_ksB2A_iff (n k : ℕ) :
    (recB2A n k).randCount < (ksB2A n k).randCount ↔ 4 ≤ n := by
  by_cases h : n < 10
  · exact (Rec.prefix_small_words n k h).2
  exact iff_of_true (Rec.prefix_large n k (by omega)).2.2.2 (by omega)

/-- Exact gate saving condition against the ripple chain. -/
theorem recA2B_size_lt_cgvA2B_iff (n k : ℕ) :
    (recA2B n k).size < (cgvA2B n k).size ↔
      n ≤ 1 ∨ n = 2 ∧ (k = 3 ∨ k = 5 ∨ 8 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 5 ≤ n := by
  by_cases h : 10 ≤ n
  · exact iff_of_true (Rec.ripple_large n k h).1 (by omega)
  by_cases ht : n = 2
  · subst n
    have eq : (recA2B 2 k).size = (ksCgvA2B 2 k).size := by
      simp [recA2B_size, recA2BGates, Rec.treeSum, Rec.gates, ksAddGates_eq, ksCgvA2B_size_eq]
      omega
    rw [eq, ksCgvA2B_size_lt_cgvA2B_iff]
    omega
  have := Rec.width k
  rw [recA2B_size, (Rec.ripple n k).1]
  interval_cases n <;>
    simp [recA2BGates, Rec.treeSum, Rec.gates, ksAddGates_eq] <;> omega

/-- Exact random word saving condition against the ripple chain. -/
theorem recA2B_randCount_lt_cgvA2B_iff (n k : ℕ) :
    (recA2B n k).randCount < (cgvA2B n k).randCount ↔
      n = 2 ∧ (k = 3 ∨ k = 9 ∨ 12 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 6 ≤ n := by
  by_cases h : 10 ≤ n
  · exact iff_of_true (Rec.ripple_large n k h).2 (by omega)
  have := Rec.width k
  have ht := Rec.two_words k
  rw [recA2B_randCount, (Rec.ripple n k).2]
  interval_cases n <;> simp [recA2BRand, Rec.treeSum, Rec.words_eq] <;> omega

end Masking.PINIConv
