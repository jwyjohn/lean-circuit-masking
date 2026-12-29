/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecB2A
public import Masking.Explore.PINIConv.RecBounds

/-!
# Cost of one balanced call and one addition

For at least two shares, mask generation and recombination together cost
at most the two calls to `fullRefresh n k` at the root. From four shares
on, the counts agree exactly.
-/

@[expose] public section

namespace Masking.PINIConv

/-- The gate overhead includes the zero gate, inverses, addition, refreshes and XOR fold. -/
theorem recB2A_size_eq (n k : ℕ) (hn : 2 ≤ n) :
    (recB2A n k).size = (recA2B n k).size + ksAddGates n (ksRounds k) + 1 +
      2 * ((ksB2ALayers n + 1) * (n - 1)) := by
  rw [recB2A_size, recB2AGates, ite_eq_left hn, recA2B_size]

/-- The random overhead includes the masks, the addition and the refreshes. -/
theorem recB2A_randCount_eq (n k : ℕ) (hn : 2 ≤ n) :
    (recB2A n k).randCount = (recA2B n k).randCount + ksAddRand n (ksRounds k) +
      (ksB2ALayers n + 1) * (n - 1) := by
  rw [recB2A_randCount, recB2ARand, ite_eq_left hn, recA2B_randCount]
  ring

/-- At four or more shares the final addition, zero, mask generation and
recombination together cost exactly one more root node. -/
theorem recB2A_extra_root (n k : ℕ) (hn : 4 ≤ n) :
    (recB2A n k).size = (recA2B n k).size + Rec.gates k n ∧
    (recB2A n k).randCount = (recA2B n k).randCount + Rec.words k n := by
  have h : ksB2ALayers n + 1 = n := by unfold ksB2ALayers; split <;> omega
  have p := ISW.pairs_count n
  rw [CGV.pairs_length] at p
  rw [recB2A_size_eq _ _ (by omega), recB2A_randCount_eq _ _ (by omega),
    h, Rec.gates, Rec.words, p]
  omega

/-- Closed cost of the recursive B2A at a power of two greater than one. -/
theorem recB2A_cost_pow (m k : ℕ) (hm : 1 ≤ m) :
    let n := 2 ^ m
    let r := ksRounds k
    let u := 2 * n * (n - 1)
    let v := m * n
    let w := (ksB2ALayers n + 1) * (n - 1)
    (recB2A n k).size = ((8 + 9 * (r - 1)) * u + 2 * (n - 1) - (1 + 3 * (r - 1)) * v) +
      (6 * n ^ 2 + n + 1 + (r - 1) * (9 * n ^ 2 - 3 * n)) + 1 + 2 * w ∧
    (recB2A n k).randCount = (3 * r + 1) * (u - v) / 2 +
      (3 * r - 1) * (n * (n - 1) / 2) + w := by
  have hn : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  dsimp only
  rw [recB2A_size_eq _ _ hn, recB2A_randCount_eq _ _ hn, recA2B_size_pow, recA2B_randCount_pow,
    ksAddGates_eq, ksAddRand_eq _ _ (one_le_ksRounds k)]
  exact ⟨rfl, rfl⟩

namespace Rec

private theorem extra (n : ℕ) (hn : 2 ≤ n) :
    (ksB2ALayers n + 1) * (n - 1) ≤ n * (n - 1) := by
  apply Nat.mul_le_mul_right
  unfold ksB2ALayers
  split <;> omega

/-- Uniform gate bounds for the Boolean to arithmetic conversion. -/
theorem bGateBounds : Bounds (fun n k => (recB2A n k).size) 27 := by
  constructor
  · intro n k
    by_cases hn : 2 ≤ n
    · rw [recB2A_size_eq n k hn, Nat.mul_assoc]
      have h := gateBounds.upper n k
      have l := (add_bounds n k hn).2
      have p : 2 * (n * (n - 1)) ≤ 9 * ksRounds k * n ^ 2 :=
        Nat.mul_le_mul (by have := one_le_ksRounds k; omega)
          (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      rw [Nat.mul_assoc 18] at h
      rw [Nat.mul_assoc 9] at l p
      have := extra n hn
      omega
    · simp [recB2A_size, recB2AGates, hn]
  · intro n k hn
    rw [recB2A_size_eq n k hn]
    have := gateBounds.lower n k hn
    omega

/-- Uniform tape bounds for the Boolean to arithmetic conversion. -/
theorem bWordBounds : Bounds (fun n k => (recB2A n k).randCount) 6 := by
  constructor
  · intro n k
    by_cases hn : 2 ≤ n
    · have p := ISW.pairs_count n
      rw [CGV.pairs_length] at p
      rw [recB2A_randCount_eq n k hn, Nat.mul_assoc]
      have h := wordBounds.upper n k
      have l := (word_bounds n k hn).2
      rw [Nat.mul_assoc 4] at h
      rw [words, p, Nat.mul_assoc 2] at l
      have := extra n hn
      omega
    · simp [recB2A_randCount, recB2ARand, hn]
  · intro n k hn
    rw [recB2A_randCount_eq n k hn]
    have := wordBounds.lower n k hn
    omega

end Rec

/-- A uniform gate bound for every share count and width. -/
theorem recB2A_size_le (n k : ℕ) :
    (recB2A n k).size ≤ 27 * n ^ 2 * (Nat.clog 2 k + 1) := Rec.bGateBounds.le n k

/-- A uniform random word bound for every share count and width. -/
theorem recB2A_randCount_le (n k : ℕ) :
    (recB2A n k).randCount ≤ 6 * n ^ 2 * (Nat.clog 2 k + 1) := Rec.bWordBounds.le n k

/-- At fixed width the gate cost is quadratic in shares. -/
theorem recB2A_size_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (recB2A n k).size) (fun n => n ^ 2) := Rec.bGateBounds.quadratic k

/-- At fixed width the random word cost is quadratic in shares. -/
theorem recB2A_randCount_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (recB2A n k).randCount) (fun n => n ^ 2) := Rec.bWordBounds.quadratic k

/-- At fixed share count of at least two the gate cost is logarithmic in width. -/
theorem recB2A_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recB2A n k).size) (fun k => Nat.log 2 k) :=
  Rec.bGateBounds.logarithmic n hn

/-- At fixed share count of at least two the random word cost is logarithmic in width. -/
theorem recB2A_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recB2A n k).randCount) (fun k => Nat.log 2 k) :=
  Rec.bWordBounds.logarithmic n hn

end Masking.PINIConv
