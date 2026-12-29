/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.PrefixProof
public import Masking.Explore.PINIJoined.Comparison

/-!
# Gate and random word costs of PINI prefix addition

Write R for the number of rounds. For `n,k ≥ 2`, one operand refresh
and the prefix products use 3R random words per unordered pair of shares.
The bounds use constants independent of both parameters.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

/-- The first round and the remaining rounds account for all rounds. -/
theorem mul_ksRounds (a k : ℕ) : a * ksRounds k = a + (ksRounds k - 1) * a := by
  rw [Nat.add_comm a, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (one_le_ksRounds k), Nat.mul_comm]

/-- If either parameter is at most one, the operation is share-wise. -/
theorem ksPiniAdd_cost_small (n k : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (ksPiniAdd n k).size = n ∧ (ksPiniAdd n k).randCount = 0 := by
  rw [ksPiniAdd, ite_eq_left h]
  exact piniAdd_cost_small n k h

/-- For `n,k ≥ 2`, the cost includes the operand refresh and both constants. -/
theorem ksPiniAdd_cost (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (ksPiniAdd n k).size = 7 * n ^ 2 + 2 + (ksRounds k - 1) * (9 * n ^ 2 - 3 * n) ∧
    (ksPiniAdd n k).randCount = 3 * ksRounds k * (n * (n - 1) / 2) := by
  rw [ksPiniAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega)]
  obtain ⟨hg, hr⟩ := prefixAfter_cost _ (fullRefresh_wellFormed n k)
  rw [hg, hr, fullRefresh_size, ksSecAdd_size_eq, ksSecAdd_randCount_eq]
  constructor
  · rw [Nat.mul_sub, Nat.mul_one, ← pow_two]
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · change n * (n - 1) / 2 + _ = _
    have := one_le_ksRounds k
    rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]

/-- For nontrivial parameters, both counts lie between constant multiples
of the square of the share count times the number of rounds. -/
theorem ksPiniAdd_round_bounds (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    7 * n ^ 2 * ksRounds k ≤ (ksPiniAdd n k).size ∧
    (ksPiniAdd n k).size ≤ 9 * n ^ 2 * ksRounds k ∧
    n ^ 2 * ksRounds k ≤ 2 * (ksPiniAdd n k).randCount ∧
    (ksPiniAdd n k).randCount ≤ 2 * n ^ 2 * ksRounds k := by
  have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have pairs := iswGates_add n
  rw [iswGates, ← pow_two] at pairs
  have step (a : ℕ) : a * ksRounds k = a + (ksRounds k - 1) * a := by
    rw [Nat.add_comm a, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (one_le_ksRounds k), Nat.mul_comm]
  obtain ⟨hg, hr⟩ := ksPiniAdd_cost n k hn hk
  rw [hg, hr, step (7 * n ^ 2), step (9 * n ^ 2)]
  refine ⟨Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)),
    Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)), ?_, ?_⟩
  · rw [show 2 * (3 * ksRounds k * (n * (n - 1) / 2)) =
        6 * (n * (n - 1) / 2) * ksRounds k by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A ceiling logarithm and one extra round cover all widths. -/
theorem ksRounds_le_clog_succ (k : ℕ) : ksRounds k ≤ Nat.clog 2 k + 1 := by
  have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
  unfold ksRounds
  omega

/-- The gate bound holds also at zero width and zero shares. -/
theorem ksPiniAdd_size_le (n k : ℕ) :
    (ksPiniAdd n k).size ≤ 9 * n ^ 2 * (Nat.clog 2 k + 1) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(ksPiniAdd_cost_small n k h).1]
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    exact le_trans (by omega : n ≤ 9 * n ^ 2) (Nat.le_mul_of_pos_right _ (by omega))
  exact (ksPiniAdd_round_bounds n k (by omega) (by omega)).2.1.trans
    (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))

/-- A uniform quadratic bound in the share count for random words. -/
theorem ksPiniAdd_randCount_le (n k : ℕ) :
    (ksPiniAdd n k).randCount ≤ 2 * n ^ 2 * (Nat.clog 2 k + 1) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(ksPiniAdd_cost_small n k h).2]
    exact Nat.zero_le _
  exact (ksPiniAdd_round_bounds n k (by omega) (by omega)).2.2.2.trans
    (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))

/-- Bounds in terms of prefix rounds imply logarithmic growth in the width. -/
theorem isThetaAtTop_of_ksRounds (f : ℕ → ℕ) (a : ℕ)
    (h : ∀ k, 2 ≤ k → ksRounds k ≤ 2 * f k ∧ f k ≤ a * ksRounds k) :
    IsThetaAtTop f (fun k => Nat.log 2 k) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨a * 2, 2, fun k hk => ?_⟩
    rw [Nat.mul_assoc]
    exact (h k hk).2.trans (Nat.mul_le_mul_left _ (ksRounds_le k hk))
  · refine ⟨4, 2, fun k hk => ?_⟩
    have := (h k hk).1
    exact (log_le_ksRounds k).trans (by omega)

/-- At a fixed share count of at least two, the gate count has order log k. -/
theorem ksPiniAdd_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksPiniAdd n k).size) (fun k => Nat.log 2 k) := by
  apply isThetaAtTop_of_ksRounds _ (9 * n ^ 2)
  intro k hk
  obtain ⟨h, u, _⟩ := ksPiniAdd_round_bounds n k hn hk
  have : ksRounds k ≤ 7 * n ^ 2 * ksRounds k := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨by omega, u⟩

/-- At a fixed share count of at least two, the random word count has order log k. -/
theorem ksPiniAdd_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksPiniAdd n k).randCount) (fun k => Nat.log 2 k) := by
  apply isThetaAtTop_of_ksRounds _ (2 * n ^ 2)
  intro k hk
  obtain ⟨_, _, h, u⟩ := ksPiniAdd_round_bounds n k hn hk
  exact ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans h, u⟩

end Masking.PINIJoined
