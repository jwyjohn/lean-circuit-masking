/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecCost
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Finite sums for balanced trees of arbitrary size

Increasing the number of leaves by one changes exactly one subtree at
each split. Its previous size is the quotient by two. Successive binary
digits thus count the smaller children along the path.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Rec

/-- Sum of the lengths of the smaller blocks at the splits. -/
def leftCount (n : ℕ) := ∑ i ∈ Finset.range n, (Nat.digits 2 i).sum

/-- Sum of all internal node sizes, with the empty tree included. -/
def mass (n : ℕ) := ∑ i ∈ Finset.range n, if i = 0 then 0 else (Nat.digits 2 i).length + 1

/-- Total number of unordered pairs over all internal nodes. -/
def pairCount (n : ℕ) := n * (n - 1) - leftCount n

variable {f : ℕ → ℕ}

private theorem increments (d : ℕ → ℕ) (h₀ : d 0 = 0) (h₁ : d 1 = f 2)
    (hs : ∀ n, 2 ≤ n → d n + f n = d (n / 2) + f (n + 1)) (n : ℕ) :
    treeSum f n = ∑ i ∈ Finset.range n, d i := by
  have step (i : ℕ) : treeSum f (i + 1) = treeSum f i + d i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : 2 ≤ i
      · rw [treeSum_split f (show 2 ≤ i + 1 by omega), treeSum_split f hi]
        have := hs i hi
        have := ih (i / 2) (by omega)
        rcases (show i - i / 2 = i / 2 ∨ i - i / 2 = i / 2 + 1 by omega) with e | e
        · rw [show (i + 1) / 2 = i / 2 by omega,
            show i + 1 - i / 2 = i / 2 + 1 by omega, e]
          omega
        · rw [show (i + 1) / 2 = i / 2 + 1 by omega,
            show i + 1 - (i / 2 + 1) = i / 2 + 1 by omega, e]
          omega
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [treeSum_leaf _ (by decide), treeSum_leaf _ (by decide), h₀]
      · rw [treeSum_split _ (by decide), treeSum_leaf _ (by decide), h₁, Nat.add_zero]
  induction n with
  | zero => rw [treeSum_leaf _ (by decide), Finset.range_zero, Finset.sum_empty]
  | succ n ih => rw [step, ih, Finset.sum_range_succ]

/-- Adding a leaf increases the sum of left sizes by the number of set bits. -/
theorem tree_left (n : ℕ) : treeSum (fun i => i / 2) n = leftCount n := by
  apply increments (fun i => (Nat.digits 2 i).sum) (by decide) (by decide) _ n
  intro i hi
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < i), List.sum_cons]
  omega

/-- A closed expression for the sum of all node sizes. -/
theorem tree_mass (n : ℕ) : treeSum id n = mass n := by
  apply increments (fun i => if i = 0 then 0 else (Nat.digits 2 i).length + 1)
    (by decide) (by decide) _ n
  intro i hi
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < i), List.length_cons]
  simp only [id_eq]
  omega

private theorem node_pairs (n : ℕ) :
    n * (n - 1) / 2 + n / 2 + n / 2 * (n / 2 - 1) +
      (n - n / 2) * (n - n / 2 - 1) = n * (n - 1) := by
  have h := pairs n
  have e (i : ℕ) : i * (i - 1) = i ^ 2 - i := by rw [Nat.mul_sub, Nat.mul_one, pow_two]
  have sq (i : ℕ) : i ≤ i ^ 2 := Nat.le_self_pow (by decide) _
  have := sq n
  have := sq (n / 2)
  have := sq (n - n / 2)
  have split : n ^ 2 + n = 2 * ((n / 2) ^ 2 + (n - n / 2) ^ 2) + 2 * (n / 2) := by
    generalize ha : n / 2 = a
    rcases (show n = 2 * a ∨ n = 2 * a + 1 by omega) with rfl | rfl
    · rw [show 2 * a - a = a by omega]; ring
    · rw [show 2 * a + 1 - a = a + 1 by omega]; ring
  simp only [e] at h ⊢
  omega

/-- The pair sum and the set bit count partition the ordered pairs of leaves. -/
theorem pair_partition (n : ℕ) :
    treeSum (fun i => i * (i - 1) / 2) n + leftCount n = n * (n - 1) := by
  rw [← tree_left]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have := ih (n / 2) (by omega)
      have := ih (n - n / 2) (by omega)
      have := node_pairs n
      rw [treeSum_split _ hn, treeSum_split (fun i => i / 2) hn]
      omega
    · simp [treeSum_leaf _ (show n < 2 by omega), show n - 1 = 0 by omega]

/-- Pairwise refresh cost for an arbitrary balanced tree. -/
theorem tree_pairs (n : ℕ) : treeSum (fun i => i * (i - 1) / 2) n = pairCount n := by
  rw [pairCount, ← pair_partition, Nat.add_sub_cancel]

/-- Every nontrivial tree contains the root pairs. -/
theorem root_le (n : ℕ) (hn : 2 ≤ n) : n * (n - 1) / 2 ≤ pairCount n := by
  rw [← tree_pairs, treeSum_split _ hn]
  exact Nat.le_add_left _ _

/-- Exactly the trees with a split have a positive pair count. -/
theorem pair_pos (n : ℕ) : 0 < pairCount n ↔ 2 ≤ n := by
  by_cases hn : 2 ≤ n
  · have := root_le n hn
    have : 2 ≤ n * (n - 1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  rw [← tree_pairs, treeSum_leaf _ (by omega)]
  omega

/-- Sum a quadratic polynomial in the basis of constants, shares and pairs. -/
theorem tree_poly (a b c : ℕ) (hf : ∀ i, f i = a * (i * (i - 1) / 2) + b * i + c) (n : ℕ) :
    treeSum f n = a * pairCount n + b * mass n + c * (n - 1) := by
  rw [← tree_pairs, ← tree_mass]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [treeSum_split _ hn, treeSum_split (fun i => i * (i - 1) / 2) hn, treeSum_split id hn,
        ih _ (by omega), ih (n - n / 2) (by omega), hf, id_eq,
        show n - 1 = (n / 2 - 1) + (n - n / 2 - 1) + 1 by omega]
      ring
    · simp [treeSum_leaf _ (show n < 2 by omega), show n - 1 = 0 by omega]

end Masking.PINIConv.Direct
