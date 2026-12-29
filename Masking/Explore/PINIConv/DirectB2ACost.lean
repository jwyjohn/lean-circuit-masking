/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectB2A

/-!
# Cost of converting only the masks

One fewer leaf saves a path in the conversion tree. The pairwise
refresh at the final addition uses the pairs saved at the old root.
All remaining refresh savings contribute to both cost measures.
-/

@[expose] public section

namespace Masking.PINIConv

open Direct PINIModQ

/-- The mask conversion uses one fewer leaf. The same zero serves both outer stages. -/
theorem piniRecB2A_size_eq (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecB2A n k).size = (piniRecA2B (n - 1) k).size + (dense k).gates n +
      2 * (n - 1 + foldWords (n - 1)) := by
  rw [piniRecB2A_size, piniRecB2AGates, ite_eq_left hn, piniRecA2B_size]

/-- The four terms count the mask conversion, addition, masks and partial refresh. -/
theorem piniRecB2A_randCount_eq (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecB2A n k).randCount = (piniRecA2B (n - 1) k).randCount +
      3 * ksRounds k * (n * (n - 1) / 2) + (n - 1) + foldWords (n - 1) := by
  rw [piniRecB2A_randCount, piniRecB2ARand, ite_eq_left hn, sumWords, words_eq,
    Nat.sub_add_cancel (show 1 ≤ n by omega), piniRecA2B_randCount]
  omega

namespace Direct

private theorem more_pairs (d : ℕ) (hd : 1 ≤ d) : pairCount d < pairCount (d + 1) := by
  have h := pair_partition d
  rw [tree_pairs] at h
  have h' := pair_partition (d + 1)
  rw [tree_pairs, Nat.add_sub_cancel, Nat.add_mul, one_mul, leftCount, Finset.sum_range_succ] at h'
  have e : d * (d - 1) + d = d * d := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  unfold leftCount at h
  have := Nat.digit_sum_le 2 d
  omega

private theorem larger (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecA2B (n - 1) k).size < (piniRecA2B n k).size ∧
    (piniRecA2B (n - 1) k).randCount < (piniRecA2B n k).randCount := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have h := more_pairs d (by omega)
  have m : mass d ≤ mass (d + 1) := by rw [mass, mass, Finset.sum_range_succ]; omega
  have := one_le_ksRounds k
  simp only [Nat.add_sub_cancel, piniRecA2B_size_eq, piniRecA2B_randCount_eq]
  exact ⟨Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left h (by omega)) (Nat.mul_le_mul_left _ m)) (by omega),
    Nat.mul_lt_mul_of_pos_left h (by omega)⟩

/-- Pair masks saved outside the path removed from the new mask conversion. -/
def spare (n : ℕ) :=
  pairCount n + ksB2ALayers n * (n - 1) - (n * (n - 1) / 2 + foldWords (n - 1))

private theorem balance (n : ℕ) (hn : 2 ≤ n) :
    spare n + (n * (n - 1) / 2 + foldWords (n - 1)) =
      pairCount n + ksB2ALayers n * (n - 1) := by
  apply Nat.sub_add_cancel
  refine Nat.add_le_add (root_le n hn) ?_
  rw [foldWords, Nat.sub_add_cancel (show 1 ≤ n by omega), ksB2ALayers]
  split
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> decide
  · have h := Nat.mul_le_mul_right (n - 1) (show n ≤ 2 * (n - 1) by omega)
    rw [Nat.mul_assoc] at h
    omega

/-- Gate saving against the pairwise SNI conversion. -/
def gateGain (n k : ℕ) :=
  piniRecA2BGates n k - piniRecA2BGates (n - 1) k + 2 * spare n

/-- Random word saving against both earlier balanced conversions. -/
def tapeGain (n k : ℕ) :=
  piniRecA2BRand n k - piniRecA2BRand (n - 1) k + spare n

private theorem gains (n k : ℕ) (hn : 2 ≤ n) : 0 < gateGain n k ∧ 0 < tapeGain n k := by
  obtain ⟨a, b⟩ := larger n k hn
  simp only [piniRecA2B_size, piniRecA2B_randCount] at a b
  unfold gateGain tapeGain
  omega

private theorem save_size (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecB2A n k).size + gateGain n k + overhead n k + RefreshKS.saving k n =
      (recB2A n k).size := by
  have h := ISW.pairs_count n
  rw [CGV.pairs_length] at h
  have := balance n hn
  have := (larger n k hn).1
  rw [piniRecB2A_size_eq n k hn, recB2A_size_eq n k hn, ← (piniRecA2B_savings n k).2.1,
    ← prefix_eq, Nat.add_mul, one_mul, gateGain, ← piniRecA2B_size, ← piniRecA2B_size,
    Core.gates]
  simp only [dense, Nat.sub_zero]
  omega

private theorem save_rand (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecB2A n k).randCount + tapeGain n k = (recB2A n k).randCount := by
  have h := words_eq k n
  rw [words, prefixRand] at h
  have := balance n hn
  have := (larger n k hn).2
  rw [piniRecB2A_randCount_eq n k hn, recB2A_randCount_eq n k hn,
    ← (piniRecA2B_savings n k).2.2.2, Nat.add_mul, one_mul, tapeGain,
    ← piniRecA2B_randCount, ← piniRecA2B_randCount]
  omega

end Direct

/-- Exact savings against each earlier balanced B2A, including both wiring cases. -/
theorem piniRecB2A_savings (n k : ℕ) :
    (piniRecB2A n k).size + gateGain n k = (xorRecB2A n k).size ∧
    (piniRecB2A n k).size + gateGain n k + overhead n k +
      (if 2 ≤ n then RefreshKS.saving k n else 0) = (recB2A n k).size ∧
    (piniRecB2A n k).randCount + tapeGain n k = (xorRecB2A n k).randCount ∧
    (piniRecB2A n k).randCount + tapeGain n k = (recB2A n k).randCount := by
  obtain ⟨a, b⟩ := xorRecB2A_savings n k
  rw [overhead_eq] at a
  by_cases hn : 2 ≤ n
  · have := Direct.save_size n k hn
    have := Direct.save_rand n k hn
    rw [ite_eq_left hn] at a ⊢
    omega
  · have h : n < 2 := by omega
    simp only [← overhead_eq, ← tree_pairs, gateGain, tapeGain, spare, piniRecA2BGates,
      piniRecA2BRand, Rec.treeSum_leaf _ h, ite_eq_right hn,
      piniRecB2A_size, piniRecB2AGates, piniRecB2A_randCount, piniRecB2ARand,
      recB2A_size, recB2AGates, recB2A_randCount, recB2ARand, show n - 1 = 0 by omega,
      Nat.mul_zero, Nat.zero_add, Nat.zero_sub] at a b ⊢
    simp_all

/-- Each saving is strict exactly when the conversion has a nontrivial root. -/
theorem piniRecB2A_lt_iff (n k : ℕ) :
    ((piniRecB2A n k).size < (xorRecB2A n k).size ↔ 2 ≤ n) ∧
    ((piniRecB2A n k).size < (recB2A n k).size ↔ 2 ≤ n) ∧
    ((piniRecB2A n k).randCount < (xorRecB2A n k).randCount ↔ 2 ≤ n) ∧
    ((piniRecB2A n k).randCount < (recB2A n k).randCount ↔ 2 ≤ n) := by
  obtain ⟨a, b, c, d⟩ := piniRecB2A_savings n k
  by_cases hn : 2 ≤ n
  · have := Direct.gains n k hn
    omega
  simp only [recB2A_size, recB2AGates, ite_eq_right hn] at b
  rw [recB2A_randCount, recB2ARand, ite_eq_right hn] at d
  rw [recB2A_size, recB2AGates, ite_eq_right hn, recB2A_randCount, recB2ARand, ite_eq_right hn]
  omega

end Masking.PINIConv
