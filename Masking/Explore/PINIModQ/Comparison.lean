/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Carry
public import Masking.Explore.PINIModQ.Costs
import Mathlib.Tactic.IntervalCases

/-!
# Exact cost comparisons for modular addition

For two or more bits and shares the difference in each cost is twice
the difference for the underlying word adders. The public operand
saves the same refresh in both reductions.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIJoined

/-- The small cases use the same gates and random words. -/
theorem carryAddQ_small (n k q : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    carryAddQ n k q = addQ n k q := by
  rw [carryAddQ, ite_eq_left h]

/-- For `n,k ≥ 2`, count both linear carry loops and one operand refresh. -/
theorem carryAddQ_cost (n k q : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (carryAddQ n k q).size = 5 * n ^ 2 + 2 * n + 2 + 6 * n ^ 2 * (k - 1) ∧
    (carryAddQ n k q).randCount = (2 * k + 1) * (n * (n - 1) / 2) := by
  obtain ⟨ga, ra⟩ := carryAdd_cost n k hn hk
  obtain ⟨gd, rd⟩ := carryReduceQ_cost n k q hk
  rw [carryAddQ, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega),
    PINIConv.seqCircuit_size, PINIConv.seqCircuit_randCount, ga, ra, gd, rd]
  constructor <;> ring

/-- Each cost changes by twice the change in the corresponding word adder.
The equalities also hold for equal costs and the small cases. -/
theorem addQ_cost_comparison (n k q : ℕ) :
    (addQ n k q).size + 2 * (carryAdd n k).size =
      (carryAddQ n k q).size + 2 * (compactAdd n k).size ∧
    (addQ n k q).randCount + 2 * (carryAdd n k).randCount =
      (carryAddQ n k q).randCount + 2 * (compactAdd n k).randCount := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ_small n k q h, (compactAdd_cost_small n k h).1, (compactAdd_cost_small n k h).2,
      (carryAdd_cost_small n k h).1, (carryAdd_cost_small n k h).2]
    exact ⟨rfl, rfl⟩
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  obtain ⟨a, b⟩ := compactAdd_cost n k hn hk
  obtain ⟨c, d⟩ := carryAdd_cost n k hn hk
  obtain ⟨e, f⟩ := addQ_cost n k q hn hk
  obtain ⟨g, i⟩ := carryAddQ_cost n k q hn hk
  rw [a, b, c, d, e, f, g, i]
  constructor <;> ring

/-- The prefix variant saves gates exactly for `n ≥ 2` and `k ≥ 8`. -/
theorem addQ_size_lt_carryAddQ_iff (n k q : ℕ) :
    (addQ n k q).size < (carryAddQ n k q).size ↔ 2 ≤ n ∧ 8 ≤ k := by
  rw [← compactAdd_size_lt_carryAdd_iff]
  have := (addQ_cost_comparison n k q).1
  omega

/-- The prefix variant saves random words exactly for `n ≥ 2` and `k ≥ 13`. -/
theorem addQ_randCount_lt_carryAddQ_iff (n k q : ℕ) :
    (addQ n k q).randCount < (carryAddQ n k q).randCount ↔ 2 ≤ n ∧ 13 ≤ k := by
  rw [← compactAdd_randCount_lt_carryAdd_iff]
  have := (addQ_cost_comparison n k q).2
  omega

/-- The widths with a gate saving for the linear variant depend on the share count. -/
theorem carryAddQ_size_lt_addQ_iff (n k q : ℕ) :
    (carryAddQ n k q).size < (addQ n k q).size ↔
      (2 ≤ n ∧ (k = 2 ∨ k = 4 ∨ k = 6)) ∨ (3 ≤ n ∧ (k = 5 ∨ k = 7)) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ_small n k q h]
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  by_cases hw : 8 ≤ k
  · have := (addQ_size_lt_carryAddQ_iff n k q).mpr ⟨hn, hw⟩
    omega
  have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have he : 2 * n < n ^ 2 ↔ 3 ≤ n := by
    rw [pow_two, Nat.mul_lt_mul_right (by omega : 0 < n)]
    omega
  rw [(addQ_cost n k q hn hk).1, (carryAddQ_cost n k q hn hk).1, ksRounds_small k (by omega)]
  interval_cases k <;> norm_num <;> omega

/-- Widths at which the linear variant saves random words. -/
theorem carryAddQ_randCount_lt_addQ_iff (n k q : ℕ) :
    (carryAddQ n k q).randCount < (addQ n k q).randCount ↔
      2 ≤ n ∧ (k = 2 ∨ (4 ≤ k ∧ k ≤ 8) ∨ k = 10 ∨ k = 11) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ_small n k q h]
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  by_cases hw : 13 ≤ k
  · have := (addQ_randCount_lt_carryAddQ_iff n k q).mpr ⟨hn, hw⟩
    omega
  have hp : 0 < n * (n - 1) / 2 := Nat.div_pos
    (by simpa using Nat.mul_le_mul hn (show 1 ≤ n - 1 by omega)) (by decide)
  rw [(addQ_cost n k q hn hk).2, (carryAddQ_cost n k q hn hk).2,
    Nat.mul_lt_mul_right hp, ksRounds_small k (by omega)]
  split_ifs <;> omega

end Masking.PINIModQ
