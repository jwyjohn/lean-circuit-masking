/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactProof
public import Masking.Explore.PINIJoined.PrefixComparison
import Mathlib.Tactic.IntervalCases

/-!
# Cost bounds for prefix addition with linear refreshes

At two or more shares, gate savings over the carry recurrence start at
eight bits. Random word savings start at thirteen bits.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

/-- Both gate bounds count the initial products and the last generate update. -/
theorem compactAdd_round_bounds (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    6 * n ^ 2 * ksRounds k ≤ (compactAdd n k).size ∧
    (compactAdd n k).size ≤ 7 * n ^ 2 * ksRounds k := by
  have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have step (a : ℕ) : a * ksRounds k = a + (ksRounds k - 1) * a := by
    rw [Nat.add_comm a, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (one_le_ksRounds k), Nat.mul_comm]
  rw [(compactAdd_cost n k hn hk).1, step (6 * n ^ 2), step (7 * n ^ 2)]
  exact ⟨Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)),
    Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩

/-- Uniform gate bound, including zero shares and zero width. -/
theorem compactAdd_size_le (n k : ℕ) :
    (compactAdd n k).size ≤ 7 * n ^ 2 * (Nat.clog 2 k + 1) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(compactAdd_cost_small n k h).1]
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    exact le_trans (by omega : n ≤ 7 * n ^ 2) (Nat.le_mul_of_pos_right _ (by omega))
  exact (compactAdd_round_bounds n k (by omega) (by omega)).2.trans
    (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))

/-- Uniform word bound for the compact adder. -/
theorem compactAdd_randCount_le (n k : ℕ) :
    (compactAdd n k).randCount ≤ 2 * n ^ 2 * (Nat.clog 2 k + 1) := by
  rw [compactAdd_randCount]
  exact ksPiniAdd_randCount_le n k

/-- At a fixed share count of at least two, the gate count has order log k. -/
theorem compactAdd_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (compactAdd n k).size) (fun k => Nat.log 2 k) := by
  apply isThetaAtTop_of_ksRounds _ (7 * n ^ 2)
  intro k hk
  obtain ⟨h, u⟩ := compactAdd_round_bounds n k hn hk
  have : ksRounds k ≤ 6 * n ^ 2 * ksRounds k := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨by omega, u⟩

/-- At a fixed share count of at least two, the word count has order log k. -/
theorem compactAdd_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (compactAdd n k).randCount) (fun k => Nat.log 2 k) := by
  simp_rw [compactAdd_randCount]
  exact ksPiniAdd_randCount_isThetaAtTop n hn

/-- The linear refreshes give a single gate threshold for all nontrivial sharings. -/
theorem compactAdd_size_lt_carryAdd_iff (n k : ℕ) :
    (compactAdd n k).size < (carryAdd n k).size ↔ 2 ≤ n ∧ 8 ≤ k := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(compactAdd_cost_small n k h).1, (carryAdd_cost_small n k h).1]
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  by_cases hw : k ≤ 11
  · have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
    rw [(compactAdd_cost n k hn hk).1, (carryAdd_cost n k hn hk).1, ksRounds_small k (by omega)]
    interval_cases k <;> norm_num <;> omega
  exact iff_of_true (lt_trans ((compactAdd_size_lt_ksPiniAdd_iff n k).mpr ⟨hn, hk⟩)
    ((ksPiniAdd_size_lt_carryAdd_iff n k).mpr (by omega))) (by omega)

/-- The random word threshold is unchanged. -/
theorem compactAdd_randCount_lt_carryAdd_iff (n k : ℕ) :
    (compactAdd n k).randCount < (carryAdd n k).randCount ↔ 2 ≤ n ∧ 13 ≤ k := by
  rw [compactAdd_randCount, ksPiniAdd_randCount_lt_carryAdd_iff]

/-- Charge each B2A copy `b` gates and `r` words, then add the share-wise
sum and prefix A2B. Strict word savings hold exactly for `2 ≤ n ∨ 0 < r`. -/
theorem compactAdd_vs_conversion (n k b r : ℕ) :
    (compactAdd n k).size < 2 * b + n + (ksCgvA2B n k).size ∧
    (compactAdd n k).randCount ≤ 2 * r + (ksCgvA2B n k).randCount ∧
    ((compactAdd n k).randCount < 2 * r + (ksCgvA2B n k).randCount ↔ 2 ≤ n ∨ 0 < r) := by
  rw [compactAdd_randCount]
  obtain ⟨hg, hr⟩ := ksPiniAdd_vs_conversion n k b r
  refine ⟨lt_of_le_of_lt ?_ hg, hr⟩
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(compactAdd_cost_small n k h).1, (ksPiniAdd_cost_small n k h).1]
  exact ((compactAdd_size_lt_ksPiniAdd_iff n k).mpr (by omega)).le

end Masking.PINIJoined
