/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectCost

/-!
# Growth of the balanced PINI conversion

The sum of the squares leaves enough room for one constant per merge,
including at every odd split.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Direct

/-- Squared sizes of internal nodes, with a linear allowance for constants. -/
theorem squares (n : ℕ) : 2 * pairCount n + mass n + n ≤ 2 * n ^ 2 := by
  have eq (i : ℕ) : i ^ 2 = 2 * (i * (i - 1) / 2) + 1 * i + 0 := by simp [Rec.pairs]
  have aux (m : ℕ) (hm : 0 < m) : Rec.treeSum (fun i => i ^ 2) m + m + 1 ≤ 2 * m ^ 2 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases ht : 2 ≤ m
      · have := ih (m / 2) (by omega) (by omega)
        have := ih (m - m / 2) (by omega) (by omega)
        have split : 2 * ((m / 2) ^ 2 + (m - m / 2) ^ 2) ≤ m ^ 2 + 1 := by
          generalize ha : m / 2 = a
          rcases (show m = 2 * a ∨ m = 2 * a + 1 by omega) with rfl | rfl
          · rw [show 2 * a - a = a by omega]
            ring_nf
            omega
          · rw [show 2 * a + 1 - a = a + 1 by omega]
            exact le_of_eq (by ring)
        rw [Rec.treeSum_split _ ht]
        omega
      rw [show m = 1 by omega, Rec.treeSum_leaf _ (by decide)]
      decide
  rw [show 2 * pairCount n + mass n = Rec.treeSum (fun i => i ^ 2) n by
    rw [tree_poly 2 1 0 eq]; simp]
  by_cases hn : n = 0
  · simp [hn, Rec.treeSum_leaf _ (by decide : 0 < 2)]
  have := aux n (by omega)
  omega

/-- The tape uses at most `3 * ksRounds k * n^2` words for all share counts.
For `2 ≤ n` it uses at least half of `ksRounds k * n^2` words. -/
theorem tape : Rec.Bounds (fun n k => (piniRecA2B n k).randCount) 3 := by
  constructor
  · intro n k
    rw [piniRecA2B_randCount_eq]
    exact Nat.mul_le_mul_left _ (by have := squares n; omega)
  · intro n k hn
    have := root_le n hn
    have := Rec.pairs n
    have : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    rw [piniRecA2B_randCount_eq, Nat.mul_assoc 3, Nat.mul_left_comm 3, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)

/-- A uniform quadratic gate bound with coefficient fourteen. -/
theorem gates : Rec.Bounds (fun n k => (piniRecA2B n k).size) 14 := by
  constructor
  · intro n k
    have hr := one_le_ksRounds k
    have h := Nat.mul_le_mul_left (7 * ksRounds k) (squares n)
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc _ 2, ← Nat.mul_assoc (7 * ksRounds k) 2,
      Nat.mul_right_comm 7 _ 2, show 7 * 2 = 14 by decide] at h
    have := Nat.mul_le_mul_right (mass n) (show 5 * ksRounds k + 2 ≤ 7 * ksRounds k by omega)
    have := Nat.le_mul_of_pos_left n (show 0 < 7 * ksRounds k by omega)
    rw [piniRecA2B_size_eq]
    omega
  · intro n k hn
    have h := tape.lower n k hn
    rw [piniRecA2B_randCount_eq] at h
    rw [piniRecA2B_size_eq]
    have := Nat.mul_le_mul_right (pairCount n) (show 3 * ksRounds k ≤ 14 * ksRounds k by omega)
    omega

end Direct

/-- Gate bound in terms of the ceiling logarithm of the width. -/
theorem piniRecA2B_size_le (n k : ℕ) :
    (piniRecA2B n k).size ≤ 14 * n ^ 2 * (Nat.clog 2 k + 1) := Direct.gates.le n k

/-- Random word bound in terms of the ceiling logarithm of the width. -/
theorem piniRecA2B_randCount_le (n k : ℕ) :
    (piniRecA2B n k).randCount ≤ 3 * n ^ 2 * (Nat.clog 2 k + 1) := Direct.tape.le n k

/-- Quadratic gate growth at fixed width. -/
theorem piniRecA2B_size_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (piniRecA2B n k).size) (fun n => n ^ 2) := Direct.gates.quadratic k

/-- Quadratic tape growth at fixed width. -/
theorem piniRecA2B_randCount_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (piniRecA2B n k).randCount) (fun n => n ^ 2) := Direct.tape.quadratic k

/-- Logarithmic gate growth for fixed share counts of at least two. -/
theorem piniRecA2B_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (piniRecA2B n k).size) (fun k => Nat.log 2 k) :=
  Direct.gates.logarithmic n hn

/-- Logarithmic tape growth for fixed share counts of at least two. -/
theorem piniRecA2B_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (piniRecA2B n k).randCount) (fun k => Nat.log 2 k) :=
  Direct.tape.logarithmic n hn

end Masking.PINIConv
