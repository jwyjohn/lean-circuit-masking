/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Addition

/-!
# Cost of conditional subtraction and addition

Each prefix addition has one generate update in its final round.
The selection uses two additional blocks of pair masks.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv PINIJoined

/-- The reduction uses a constant for the negative modulus and a supplied zero. -/
theorem reduceGates_eq (n k : ℕ) :
    reduceGates n k = 10 * n ^ 2 + 2 * n + 1 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) := by
  have h := iswGates_add n
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  rw [reduceGates, prefixGates, Nat.mul_sub n n 1, Nat.mul_one, ← pow_two]
  omega

/-- One prefix addition and two blocks of pair masks. -/
theorem reduceRand_eq (n k : ℕ) :
    reduceRand n k = (3 * ksRounds k + 1) * (n * (n - 1) / 2) := by
  have := one_le_ksRounds k
  rw [reduceRand, prefixRand, ksAddRand_eq _ _ (one_le_ksRounds k), selectRand, ← Nat.add_mul,
    show 3 * ksRounds k - 1 + 2 = 3 * ksRounds k + 1 by omega]

/-- Closed counts for standalone conditional subtraction. -/
theorem reduceQ_cost_eq (n k q : ℕ) :
    (reduceQ n k q).size =
      10 * n ^ 2 + 2 * n + 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) ∧
    (reduceQ n k q).randCount = (3 * ksRounds k + 1) * (n * (n - 1) / 2) := by
  rw [(reduceQ_cost n k q).1, (reduceQ_cost n k q).2, reduceGates_eq, reduceRand_eq]
  exact ⟨by omega, rfl⟩

/-- The share-wise sum costs one gate per share in the small cases. -/
theorem addQ_cost_small (n k q : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (addQ n k q).size = n + (reduceQ n k q).size ∧
    (addQ n k q).randCount = (reduceQ n k q).randCount := by
  rw [addQ, seqCircuit_size, seqCircuit_randCount, (compactAdd_cost_small n k h).1,
    (compactAdd_cost_small n k h).2, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- Exact gate and random word counts for two prefix additions and selection. -/
theorem addQ_cost (n k q : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (addQ n k q).size = 17 * n ^ 2 + 2 * n + 2 +
      2 * ((ksRounds k - 1) * (7 * n ^ 2 - 2 * n)) ∧
    (addQ n k q).randCount = (6 * ksRounds k + 1) * (n * (n - 1) / 2) := by
  obtain ⟨ga, ra⟩ := compactAdd_cost n k hn hk
  obtain ⟨gd, rd⟩ := reduceQ_cost_eq n k q
  rw [addQ, seqCircuit_size, seqCircuit_randCount, ga, ra, gd, rd, ← Nat.add_mul]
  exact ⟨by omega, by rw [show 3 * ksRounds k + (3 * ksRounds k + 1) = 6 * ksRounds k + 1 by omega]⟩

/-- Bound an initial cost and the following full rounds by a fixed cost per round. -/
theorem rounds_bound {a b c : ℕ} (k : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
    a + (ksRounds k - 1) * b ≤ c * ksRounds k := by
  apply (Nat.add_le_add ha (Nat.mul_le_mul_left (ksRounds k - 1) hb)).trans_eq
  rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (one_le_ksRounds k),
    Nat.mul_comm]

/-- The two constant gates require a positive share count for this bound. -/
theorem addQ_size_le (n k q : ℕ) (hn : 1 ≤ n) :
    (addQ n k q).size ≤ 19 * n ^ 2 * (Nat.clog 2 k + 1) := by
  have sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(addQ_cost_small n k q h).1, (reduceQ_cost_eq n k q).1, ← Nat.add_assoc]
    exact rounds_bound k (by omega) (by omega)
  have sq' : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  rw [(addQ_cost n k q (by omega) (by omega)).1, Nat.mul_left_comm 2 (ksRounds k - 1)]
  exact rounds_bound k (by omega) (by omega)

/-- Bound the declared random words at every share count and width. -/
theorem addQ_randCount_le (n k q : ℕ) :
    (addQ n k q).randCount ≤ 4 * n ^ 2 * (Nat.clog 2 k + 1) := by
  have h : (addQ n k q).randCount ≤ (6 * ksRounds k + 1) * (n * (n - 1) / 2) := by
    by_cases h : k ≤ 1 ∨ n ≤ 1
    · rw [(addQ_cost_small n k q h).2, (reduceQ_cost_eq n k q).2]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (addQ_cost n k q (by omega) (by omega)).2.le
  have := one_le_ksRounds k
  have le : n * (n - 1) ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (8 * ksRounds k) * (n * (n - 1) / 2) := h.trans (Nat.mul_le_mul_right _ (by omega))
    _ = (8 * (n * (n - 1) / 2)) * ksRounds k := Nat.mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul (by omega) (ksRounds_le_clog_succ k)

end Masking.PINIModQ
