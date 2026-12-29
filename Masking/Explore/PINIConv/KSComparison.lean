/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSBounds
import Mathlib.Tactic.IntervalCases

/-!
# When the prefix conversion uses fewer gates

Both conversions use the same resharing stages and the same number of additions.
At width ten the prefix recursion needs a fourth round. Its cost at that width
depends on the share count.
-/

@[expose] public section

namespace Masking.PINIConv

private theorem rounds_bound (k : ℕ) (hk : 11 ≤ k) :
    2 ≤ ksRounds k ∧ 3 * ksRounds k - 1 ≤ k := by
  constructor
  · by_contra! h
    have h₁ := le_two_pow_ksRounds k
    have h₂ : 2 ^ ksRounds k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_cases h : ksRounds k ≤ 4
  · omega
  let m := ksRounds k - 1
  have hm : 4 ≤ m := by unfold m; omega
  have hp : 2 ^ m < k - 1 := by
    apply Nat.pow_lt_of_lt_clog
    unfold m ksRounds at *
    omega
  have bound (j : ℕ) (hj : 4 ≤ j) : 3 * j ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have := bound m hm
  unfold m at *
  omega

private theorem large_width (n k : ℕ) (hn : 2 ≤ n) (hk : 11 ≤ k) :
    ksAddGates n (ksRounds k) < 3 * n ^ 2 * k := by
  obtain ⟨hr, hb⟩ := rounds_bound k hk
  have hn' : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have h : 3 * n ≤ 9 * n ^ 2 := by omega
  let m := ksRounds k - 1
  have hm : 1 ≤ m := by unfold m; omega
  have he : m * (9 * n ^ 2 - 3 * n) + m * (3 * n) = m * (9 * n ^ 2) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  have hl := Nat.le_mul_of_pos_left (3 * n) hm
  rw [ksAddGates_eq]
  calc
    _ < 6 * n ^ 2 + m * (9 * n ^ 2) := by
      unfold m at he hl ⊢
      omega
    _ = 3 * n ^ 2 * (3 * m + 2) := by ring
    _ ≤ 3 * n ^ 2 * k := Nat.mul_le_mul_left _ (by unfold m; omega)

private theorem small_width (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 10) :
    ksAddGates n (ksRounds k) < 3 * n ^ 2 * k ↔
      k = 3 ∨ k = 5 ∨ 8 ≤ k ∧ (k ≠ 10 ∨ n = 2) := by
  have lower : 2 * n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hn
  have casesN : n = 2 ∧ n ^ 2 = 4 ∨ 3 ≤ n ∧ 3 * n ≤ n ^ 2 := by
    by_cases h : n = 2
    · exact Or.inl (by simp [h])
    · rw [pow_two]
      exact Or.inr ⟨by omega, Nat.mul_le_mul_right _ (by omega)⟩
  have small : ∀ i : Fin 11, ksRounds i.val =
      if i.val ≤ 3 then 1 else if i.val ≤ 5 then 2 else if i.val ≤ 9 then 3 else 4 := by decide
  rw [ksAddGates_eq, small ⟨k, by omega⟩]
  interval_cases k <;> norm_num <;> omega

/-- Exact width condition for the gate saving of one addition with at least two shares. -/
theorem ksSecAdd_size_lt_secAdd_iff (n k : ℕ) (hn : 2 ≤ n) :
    (ksSecAdd n k).size < (secAdd n k).size ↔
      k = 3 ∨ k = 5 ∨ 8 ≤ k ∧ (k ≠ 10 ∨ n = 2) := by
  rw [ksSecAdd_size, secAdd_size, Nat.add_lt_add_iff_right]
  by_cases hk : 1 ≤ k
  · rw [secAddGates_eq n k hk]
    by_cases h : 11 ≤ k
    · exact iff_of_true (large_width n k hn h) (by omega)
    exact small_width n k hn hk (by omega)
  have := iswGates_add n
  rw [show k = 0 by omega, ksAddGates_eq, show ksRounds 0 = 1 by decide, secAddGates]
  omega

/-- Exact comparison of the two complete A2B circuits, including zero and one share. -/
theorem ksCgvA2B_size_lt_cgvA2B_iff (n k : ℕ) :
    (ksCgvA2B n k).size < (cgvA2B n k).size ↔
      2 ≤ n ∧ (k = 3 ∨ k = 5 ∨ 8 ≤ k ∧ (k ≠ 10 ∨ n = 2)) := by
  rw [ksCgvA2B_size, cgvA2B_size, ksCgvGates, cgvA2BGates]
  by_cases hn : 2 ≤ n
  · rw [and_iff_right hn, ← ksSecAdd_size_lt_secAdd_iff n k hn, ksSecAdd_size, secAdd_size,
      Nat.add_lt_add_iff_right, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left (by omega : 0 < n - 1),
      Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_right]
  · simp [show n - 1 = 0 by omega, hn]

end Masking.PINIConv
