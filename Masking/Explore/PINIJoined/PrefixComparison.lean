/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.PrefixBounds
public import Masking.Explore.PINIJoined.CarryProof
import Mathlib.Tactic.IntervalCases

/-!
# Cost comparisons for the prefix adder

The carry and prefix adders switch to the same share-wise gates at small
parameters. The comparisons with conversion paths charge independent
tapes for both input conversions and include the share-wise addition.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

/-- The first four round counts up to the last width with no word saving. -/
theorem ksRounds_small (k : ℕ) (hk : k ≤ 12) :
    ksRounds k = if k ≤ 3 then 1 else if k ≤ 5 then 2 else if k ≤ 9 then 3 else 4 := by
  have small : ∀ i : Fin 13, ksRounds i.val =
      if i.val ≤ 3 then 1 else if i.val ≤ 5 then 2 else if i.val ≤ 9 then 3 else 4 := by decide
  exact small ⟨k, by omega⟩

private theorem rounds_lt (k : ℕ) : 3 * ksRounds k < k ↔ 13 ≤ k := by
  by_cases hk : k ≤ 12
  · rw [ksRounds_small k hk]
    split_ifs <;> omega
  refine iff_of_true ?_ (by omega)
  by_cases h : ksRounds k ≤ 4
  · omega
  have bound (m : ℕ) (hm : 4 ≤ m) : 3 * (m + 1) ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hpow : 2 ^ (ksRounds k - 1) < k - 1 := by
    apply Nat.pow_lt_of_lt_clog
    unfold ksRounds at *
    omega
  have := bound (ksRounds k - 1) (by omega)
  omega

/-- The gate comparison has a share-count exception at width eleven. -/
theorem ksPiniAdd_size_lt_carryAdd_iff (n k : ℕ) :
    (ksPiniAdd n k).size < (carryAdd n k).size ↔
      2 ≤ n ∧ (k = 9 ∨ k = 11 ∧ n = 2 ∨ 12 ≤ k) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(ksPiniAdd_cost_small n k h).1, (carryAdd_cost_small n k h).1]
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  rw [(carryAdd_cost n k hn hk).1]
  by_cases hw : k ≤ 12
  · have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
    have casesN : n = 2 ∧ n ^ 2 = 4 ∨ 3 ≤ n ∧ 3 * n ≤ n ^ 2 := by
      by_cases e : n = 2
      · exact Or.inl (by simp [e])
      · rw [pow_two]
        exact Or.inr ⟨by omega, Nat.mul_le_mul_right n (by omega)⟩
    rw [(ksPiniAdd_cost n k hn hk).1, ksRounds_small k hw]
    interval_cases k <;> norm_num <;> omega
  refine iff_of_true ?_ (by omega)
  have bound : 3 * ksRounds k ≤ k - 1 := by
    have := (rounds_lt k).mpr (by omega)
    omega
  calc
    _ ≤ 9 * n ^ 2 * ksRounds k := (ksPiniAdd_round_bounds n k hn hk).2.1
    _ = 3 * n ^ 2 * (3 * ksRounds k) := by ring
    _ ≤ 3 * n ^ 2 * (k - 1) := Nat.mul_le_mul_left _ bound
    _ < _ := Nat.lt_add_of_pos_left (by positivity)

/-- The random word saving begins at width thirteen for every nontrivial sharing. -/
theorem ksPiniAdd_randCount_lt_carryAdd_iff (n k : ℕ) :
    (ksPiniAdd n k).randCount < (carryAdd n k).randCount ↔ 2 ≤ n ∧ 13 ≤ k := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(ksPiniAdd_cost_small n k h).2, (carryAdd_cost_small n k h).2]
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  have mul : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  have pairs : 0 < n * (n - 1) / 2 := by omega
  rw [(ksPiniAdd_cost n k hn hk).2, (carryAdd_cost n k hn hk).2, Nat.mul_lt_mul_right pairs,
    and_iff_right hn, rounds_lt]

/-- With at least two shares, the final A2B alone costs strictly more in
both measures than the prefix adder with the operand refresh. -/
theorem ksPiniAdd_lt_ksCgvA2B (n k : ℕ) (hn : 2 ≤ n) :
    (ksPiniAdd n k).size < (ksCgvA2B n k).size ∧
    (ksPiniAdd n k).randCount < (ksCgvA2B n k).randCount := by
  have pos : 0 < n - 1 := by omega
  have hmul (a : ℕ) := Nat.le_mul_of_pos_left a pos
  have hd := Nat.mul_pos (show 0 < n by omega) pos
  have h₁ := hmul (ksAddGates n (ksRounds k))
  have h₂ := hmul ((3 * ksRounds k - 1) * (n * (n - 1) / 2))
  have h₃ : (n - 1) * (2 * n) = 2 * (n * (n - 1)) := by ring
  have h₄ := hmul n
  rw [ksCgvA2B_size, ksCgvGates_eq, ksCgvA2B_randCount_eq,
    Nat.mul_add (n - 1) (2 * n), Nat.mul_add (n - 1) n,
    h₃, Nat.mul_comm (n - 1) n]
  rw [Nat.mul_comm (n - 1) n] at h₄
  by_cases hk : k ≤ 1
  · obtain ⟨hg, hr⟩ := ksPiniAdd_cost_small n k (.inl hk)
    omega
  rw [ksPiniAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega)]
  obtain ⟨hg, hr⟩ := prefixAfter_cost _ (fullRefresh_wellFormed n k)
  rw [hg, hr, fullRefresh_size, ksSecAdd_size, ksSecAdd_randCount_eq,
    show (fullRefresh n k).randCount = n * (n - 1) / 2 from rfl]
  omega

/-- The comparison holds for arbitrary B2A costs. A nonzero random
budget in either B2A suffices for strict word savings even at one share. -/
theorem ksPiniAdd_vs_conversion (n k b r : ℕ) :
    (ksPiniAdd n k).size < 2 * b + n + (ksCgvA2B n k).size ∧
    (ksPiniAdd n k).randCount ≤ 2 * r + (ksCgvA2B n k).randCount ∧
    ((ksPiniAdd n k).randCount < 2 * r + (ksCgvA2B n k).randCount ↔ 2 ≤ n ∨ 0 < r) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨hg, hr⟩ := ksPiniAdd_lt_ksCgvA2B n k hn
    omega
  obtain ⟨hg, hr⟩ := ksPiniAdd_cost_small n k (.inr (by omega))
  rw [hg, hr, ksCgvA2B_size_eq, ksCgvA2B_randCount_eq, show n - 1 = 0 by omega]
  simp only [Nat.zero_mul]
  omega

/-- Compare with two Coron conversions, a share-wise sum and prefix A2B. -/
theorem ksPiniAdd_vs_coron (n k : ℕ) :
    (ksPiniAdd n k).size < 2 * (coronB2A n k).size + n + (ksCgvA2B n k).size ∧
    (ksPiniAdd n k).randCount ≤ 2 * (coronB2A n k).randCount + (ksCgvA2B n k).randCount ∧
    ((ksPiniAdd n k).randCount < 2 * (coronB2A n k).randCount + (ksCgvA2B n k).randCount ↔
      2 ≤ n) := by
  obtain ⟨g, r, h⟩ := ksPiniAdd_vs_conversion n k (coronB2A n k).size (coronB2A n k).randCount
  refine ⟨g, r, h.trans (or_iff_left_of_imp fun hp => ?_)⟩
  by_contra hn
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [coronB2A_randCount, coronRand] at hp

/-- Compare with two BCZ conversions, a share-wise sum and prefix A2B. -/
theorem ksPiniAdd_vs_bcz (n k : ℕ) :
    (ksPiniAdd n k).size < 2 * (bczB2A n k).size + n + (ksCgvA2B n k).size ∧
    (ksPiniAdd n k).randCount ≤ 2 * (bczB2A n k).randCount + (ksCgvA2B n k).randCount ∧
    ((ksPiniAdd n k).randCount < 2 * (bczB2A n k).randCount + (ksCgvA2B n k).randCount ↔
      2 ≤ n) := by
  obtain ⟨g, r, h⟩ := ksPiniAdd_vs_conversion n k (bczB2A n k).size (bczB2A n k).randCount
  refine ⟨g, r, h.trans (or_iff_left_of_imp fun hp => ?_)⟩
  by_contra hn
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [bczB2A_randCount, bczRand] at hp

end Masking.PINIJoined
