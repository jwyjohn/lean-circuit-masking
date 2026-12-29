/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectA2B
public import Masking.Explore.PINIConv.SplitSums
public import Masking.Explore.PINIConv.RefreshConversions

/-!
# Exact costs of the PINI tree

Every split saves one independent refresh against the pairwise SNI tree.
The original SNI tree also pays for a constant and the larger propagate
updates. The formulas include trees with unequal subtrees.
-/

@[expose] public section

namespace Masking.PINIConv

open Rec PINIModQ

namespace Direct

/-- The extra gates of the original prefix core summed over all splits. -/
def overhead (n k : ℕ) := n - 1 + (ksRounds k - 1) * (4 * pairCount n + mass n)

/-- The original core pays for the all-ones constant and the larger refreshes. -/
theorem prefix_eq (n k : ℕ) :
    prefixGates n k + RefreshKS.saving k n = ksAddGates n (ksRounds k) := by
  have h : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  rw [prefixGates, ksAddGates_eq, RefreshKS.saving,
    show 9 * n ^ 2 - 3 * n = (7 * n ^ 2 - 2 * n) + (2 * n ^ 2 - n) by omega, Nat.mul_add]
  omega

/-- The two embedded pairwise adders have the same costs. -/
theorem prefix_cost (n k : ℕ) :
    (xorRefreshAdder k).size n = prefixGates n k ∧
    RefreshKS.words (fullRefresh n k) = prefixRand n k := by
  have h := (RefreshKS.full_cost n k).1
  have e := prefix_eq n k
  unfold RefreshKS.saving at e
  exact ⟨show RefreshKS.gates (fullRefresh n k) = _ by omega, (RefreshKS.full_cost n k).2⟩

/-- All gates of one split, including its zero wire. -/
theorem gates_eq (k n : ℕ) : (dense k).gates n =
    14 * ksRounds k * (n * (n - 1) / 2) + (5 * ksRounds k + 2) * n + 1 := by
  have hp := pairs n
  have h := ISW.pairs_count n
  rw [CGV.pairs_length] at h
  have e : 7 * n ^ 2 - 2 * n = 14 * (n * (n - 1) / 2) + 5 * n := by omega
  have hr := Nat.sub_add_cancel (one_le_ksRounds k)
  simp only [Core.gates, dense, Nat.sub_zero, prefixGates, e]
  nth_rw 1 [← h]
  rw [← hr, Nat.add_sub_cancel, ← hp]
  ring

/-- Each split uses three blocks of pair masks per round. -/
theorem words_eq (k n : ℕ) : words k n = 3 * ksRounds k * (n * (n - 1) / 2) := by
  rw [words, prefixRand, ksAddRand_eq _ _ (one_le_ksRounds k), Nat.add_comm,
    ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := one_le_ksRounds k; omega)]

/-- Closed form for the saving on the propagate refreshes. -/
theorem overhead_eq (n k : ℕ) : treeSum (RefreshKS.saving k) n = overhead n k := by
  rw [tree_poly (4 * (ksRounds k - 1)) (ksRounds k - 1) 1, overhead]
  · ring
  intro i
  have := pairs i
  rw [RefreshKS.saving, show 2 * i ^ 2 - i = 4 * (i * (i - 1) / 2) + i by omega]
  ring

private theorem saved (n k : ℕ) :
    piniRecA2BGates n k + 2 * pairCount n = treeSum (xorRefreshAdder k).nodeGates n := by
  rw [piniRecA2BGates, ← tree_pairs]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have h := ISW.pairs_count n
      rw [CGV.pairs_length] at h
      rw [treeSum_split _ hn, treeSum_split (fun i => i * (i - 1) / 2) hn,
        treeSum_split (xorRefreshAdder k).nodeGates hn, ← ih (n / 2) (by omega),
        ← ih (n - n / 2) (by omega), Adder.nodeGates, (prefix_cost n k).1, Core.gates]
      simp only [dense, Nat.sub_zero]
      omega
    simp [treeSum_leaf _ (show n < 2 by omega)]

end Direct

open Direct

/-- Recurrence for every nonleaf, with both exact circuit counts. -/
theorem piniRecA2B_split (n k : ℕ) (hn : 2 ≤ n) :
    (piniRecA2B n k).size = (piniRecA2B (n / 2) k).size + (piniRecA2B (n - n / 2) k).size +
      (dense k).gates n ∧
    (piniRecA2B n k).randCount = (piniRecA2B (n / 2) k).randCount +
      (piniRecA2B (n - n / 2) k).randCount + 3 * ksRounds k * (n * (n - 1) / 2) := by
  simp only [piniRecA2B_size, piniRecA2B_randCount, piniRecA2BGates, piniRecA2BRand]
  rw [← Direct.words_eq]
  exact ⟨treeSum_split _ hn, treeSum_split _ hn⟩

/-- Gate count at every share count as a finite sum over binary digits. -/
theorem piniRecA2B_size_eq (n k : ℕ) : (piniRecA2B n k).size =
    14 * ksRounds k * pairCount n + (5 * ksRounds k + 2) * mass n + (n - 1) := by
  rw [piniRecA2B_size, piniRecA2BGates, tree_poly _ _ _ (Direct.gates_eq k), one_mul]

/-- Random word count for arbitrary splits at the midpoint. -/
theorem piniRecA2B_randCount_eq (n k : ℕ) :
    (piniRecA2B n k).randCount = 3 * ksRounds k * pairCount n := by
  rw [piniRecA2B_randCount, piniRecA2BRand, tree_poly (3 * ksRounds k) 0 0]
  · simp
  intro i
  simp [Direct.words_eq]

/-- Gate count on a perfect tree. -/
theorem piniRecA2B_size_pow (h k : ℕ) :
    (piniRecA2B (2 ^ h) k).size =
      7 * ksRounds k * (2 * 2 ^ h * (2 ^ h - 1)) + (2 ^ h - 1) -
        2 * (ksRounds k - 1) * (h * 2 ^ h) := by
  have e := treeSum_pow (dense k).gates (7 * ksRounds k) (2 * (ksRounds k - 1)) 1 1 (by
    intro i
    rw [Direct.gates_eq, ← pairs, ← Nat.sub_add_cancel (one_le_ksRounds k), Nat.add_sub_cancel]
    ring) h
  simp only [one_mul] at e
  rw [piniRecA2B_size, piniRecA2BGates, ← e, Nat.add_sub_cancel]

/-- Tape length on a perfect tree. -/
theorem piniRecA2B_randCount_pow (h k : ℕ) :
    (piniRecA2B (2 ^ h) k).randCount =
      3 * ksRounds k * (2 * 2 ^ h * (2 ^ h - 1) - h * 2 ^ h) / 2 := by
  have e := treeSum_pow (Direct.words k) (3 * ksRounds k) (3 * ksRounds k) 0 2 (by
    intro i
    rw [Direct.words_eq, Nat.mul_left_comm 2, ← Nat.mul_add, pairs]
    rfl) h
  rw [piniRecA2B_randCount, piniRecA2BRand, Nat.mul_sub]
  omega

/-- Closed savings against the two balanced SNI trees. -/
theorem piniRecA2B_savings (n k : ℕ) :
    (piniRecA2B n k).size + 2 * pairCount n = (xorRecA2B n k).size ∧
    (piniRecA2B n k).size + 2 * pairCount n + overhead n k = (recA2B n k).size ∧
    (piniRecA2B n k).randCount + pairCount n = (xorRecA2B n k).randCount ∧
    (piniRecA2B n k).randCount + pairCount n = (recA2B n k).randCount := by
  have hg : (piniRecA2B n k).size + 2 * pairCount n = (xorRecA2B n k).size := by
    rw [piniRecA2B_size, xorRecA2B, (Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1]
    exact Direct.saved n k
  have hr : (piniRecA2B n k).randCount + pairCount n = (recA2B n k).randCount := by
    rw [piniRecA2B_randCount_eq, recA2B_randCount, recA2BRand,
      tree_poly (3 * ksRounds k + 1) 0 0]
    · ring
    intro i
    simp [Rec.words_eq]
  obtain ⟨a, b⟩ := xorRecA2B_savings n k
  rw [overhead_eq] at a
  exact ⟨hg, by rw [hg, a], hr.trans b.symm, hr⟩

/-- Both gate savings and both tape savings are strict exactly at a split. -/
theorem piniRecA2B_lt_iff (n k : ℕ) :
    ((piniRecA2B n k).size < (xorRecA2B n k).size ↔ 2 ≤ n) ∧
    ((piniRecA2B n k).size < (recA2B n k).size ↔ 2 ≤ n) ∧
    ((piniRecA2B n k).randCount < (xorRecA2B n k).randCount ↔ 2 ≤ n) ∧
    ((piniRecA2B n k).randCount < (recA2B n k).randCount ↔ 2 ≤ n) := by
  obtain ⟨a, b, c, d⟩ := piniRecA2B_savings n k
  have := pair_pos n
  by_cases h : 2 ≤ n
  · omega
  rw [← overhead_eq, treeSum_leaf _ (by omega)] at b
  omega

end Masking.PINIConv
