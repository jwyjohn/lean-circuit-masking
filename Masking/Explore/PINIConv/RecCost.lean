/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecA2B
public import Masking.Explore.PINIConv.KSCost

/-!
# Exact costs of the balanced split

The local gate and tape costs are quadratic polynomials in the share count.
For a power of two, each depth has the same total share count. The sum of
the squared counts over internal nodes is twice the number of ordered pairs
of distinct leaves.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

/-- Twice the mask count for one complete pairwise refresh. -/
theorem pairs (n : ℕ) : 2 * (n * (n - 1) / 2) + n = n ^ 2 := by
  have h := ISW.pairs_count n
  rw [CGV.pairs_length] at h
  rw [h]
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel]; ring

/-- Gate cost of one merge with the linear term moved to the left. -/
theorem gates_eq (k n : ℕ) :
    gates k n + (1 + 3 * (ksRounds k - 1)) * n =
      (8 + 9 * (ksRounds k - 1)) * n ^ 2 + 2 := by
  have h : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have p := ISW.pairs_count n
  rw [CGV.pairs_length] at p
  have := pairs n
  have e : 9 * n ^ 2 - 3 * n + 3 * n = 9 * n ^ 2 := by omega
  have f := congrArg ((ksRounds k - 1) * ·) e
  rw [Nat.mul_add] at f
  rw [gates, ksAddGates_eq, Nat.add_mul, Nat.add_mul 8, Nat.mul_assoc 3,
    Nat.mul_assoc 9, Nat.mul_left_comm 3, Nat.mul_left_comm 9 (ksRounds k - 1)]
  omega

/-- Each merge uses one random word per pair in each refresh and each product. -/
theorem words_eq (k n : ℕ) : words k n = (3 * ksRounds k + 1) * (n * (n - 1) / 2) := by
  have := one_le_ksRounds k
  rw [words, ksAddRand_eq _ _ (one_le_ksRounds k), ← Nat.add_mul,
    show 2 + (3 * ksRounds k - 1) = 3 * ksRounds k + 1 by omega]

/-- Solve the balanced recurrence on powers of two for a quadratic node cost.
The scale factor permits a half integral cost per ordered pair. -/
theorem treeSum_pow (f : ℕ → ℕ) (a b c d : ℕ)
    (hf : ∀ n, d * f n + b * n = a * n ^ 2 + c) (m : ℕ) :
    d * treeSum f (2 ^ m) + b * (m * 2 ^ m) =
      a * (2 * 2 ^ m * (2 ^ m - 1)) + c * (2 ^ m - 1) := by
  have aux (i : ℕ) :
      d * treeSum f (2 ^ i) + b * (i * 2 ^ i) + a * 2 * 2 ^ i + c =
        a * 2 * (2 ^ i) ^ 2 + c * 2 ^ i := by
    induction i with
    | zero => simp [treeSum_leaf f (show 1 < 2 by decide)]
    | succ i ih =>
      have pos : 0 < 2 ^ i := by positivity
      rw [pow_succ, treeSum_split f (by omega), show 2 ^ i * 2 / 2 = 2 ^ i by omega,
        show 2 ^ i * 2 - 2 ^ i = 2 ^ i by omega]
      have algebra (t w x : ℕ) :
          d * (t + t + w) + b * ((i + 1) * (x * 2)) + a * 2 * (x * 2) + c + c =
            2 * (d * t + b * (i * x) + a * 2 * x + c) + (d * w + b * (x * 2)) := by ring
      refine Nat.add_right_cancel (m := c) ?_
      rw [algebra, ih, hf]
      ring
  have he := Nat.sub_add_cancel (show 1 ≤ 2 ^ m from Nat.one_le_pow _ _ (by decide))
  have eq : a * (2 * 2 ^ m * (2 ^ m - 1)) + c * (2 ^ m - 1) + a * 2 * 2 ^ m + c =
      a * 2 * (2 ^ m) ^ 2 + c * 2 ^ m := by
    calc
      _ = a * (2 * 2 ^ m * (2 ^ m - 1 + 1)) + c * (2 ^ m - 1 + 1) := by ring
      _ = _ := by rw [he]; ring
  exact Nat.add_right_cancel (Nat.add_right_cancel ((aux m).trans eq.symm))

end Rec

/-- Exact recurrence for gate count, including the zero gate at this split. -/
theorem recA2B_size_split (n k : ℕ) (hn : 2 ≤ n) :
    (recA2B n k).size = (recA2B (n / 2) k).size + (recA2B (n - n / 2) k).size +
      Rec.gates k n := by
  simp only [recA2B_size]
  exact Rec.treeSum_split _ hn

/-- Exact recurrence for the random count. -/
theorem recA2B_randCount_split (n k : ℕ) (hn : 2 ≤ n) :
    (recA2B n k).randCount = (recA2B (n / 2) k).randCount +
      (recA2B (n - n / 2) k).randCount + Rec.words k n :=
  Rec.treeSum_split _ hn

/-- Closed gate count for a perfect binary tree of height `m`. -/
theorem recA2B_size_pow (m k : ℕ) :
    (recA2B (2 ^ m) k).size =
      (8 + 9 * (ksRounds k - 1)) * (2 * 2 ^ m * (2 ^ m - 1)) + 2 * (2 ^ m - 1) -
        (1 + 3 * (ksRounds k - 1)) * (m * 2 ^ m) := by
  have h := Rec.treeSum_pow (Rec.gates k) (8 + 9 * (ksRounds k - 1))
    (1 + 3 * (ksRounds k - 1)) 2 1 (by simpa using Rec.gates_eq k) m
  rw [recA2B_size, recA2BGates, ← h, one_mul, Nat.add_sub_cancel]

/-- Closed random word count for a perfect binary tree of height `m`. -/
theorem recA2B_randCount_pow (m k : ℕ) :
    (recA2B (2 ^ m) k).randCount =
      (3 * ksRounds k + 1) * (2 * 2 ^ m * (2 ^ m - 1) - m * 2 ^ m) / 2 := by
  let a := 3 * ksRounds k + 1
  have h := Rec.treeSum_pow (Rec.words k) a a 0 2 (by
    intro n
    rw [Rec.words_eq, Nat.mul_left_comm 2, ← Nat.mul_add, Rec.pairs]
    rfl) m
  rw [recA2B_randCount, recA2BRand, Nat.mul_sub]
  unfold a at h
  omega

end Masking.PINIConv
