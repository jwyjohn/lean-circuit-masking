/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecCost
public import Masking.Complexity.Asymptotics

/-!
# Quadratic dependence on shares and logarithmic dependence on width

For an odd split, twice the sum of the squared child counts exceeds the
squared parent count by one. A linear correction in the induction bound
accounts for every such split.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

private theorem split_sq (n : ℕ) :
    2 * (n / 2) ^ 2 + 2 * (n - n / 2) ^ 2 ≤ n ^ 2 + 1 := by
  generalize h : n / 2 = a
  rcases (show n = 2 * a ∨ n = 2 * a + 1 by omega) with rfl | rfl
  · rw [show 2 * a - a = a by omega]
    exact le_trans (le_of_eq (by ring : 2 * a ^ 2 + 2 * a ^ 2 = (2 * a) ^ 2)) (Nat.le_succ _)
  · rw [show 2 * a + 1 - a = a + 1 by omega]
    exact le_of_eq (by ring)

/-- The cost of all internal nodes is at most twice the quadratic bound at the root. -/
theorem treeSum_le {f : ℕ → ℕ} {C : ℕ} (h : ∀ i, 2 ≤ i → f i ≤ C * i ^ 2) (n : ℕ) :
    treeSum f n ≤ 2 * C * n ^ 2 := by
  have aux (m : ℕ) (hm : 0 < m) : treeSum f m + C * (m + 1) ≤ 2 * C * m ^ 2 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases ht : 2 ≤ m
      · have hl := ih (m / 2) (by omega) (by omega)
        have hr := ih (m - m / 2) (by omega) (by omega)
        have hs := Nat.mul_le_mul_left C (split_sq m)
        have he : C * (m / 2 + 1) + C * (m - m / 2 + 1) = C * (m + 1) + C := by
          rw [← Nat.mul_add, show m / 2 + 1 + (m - m / 2 + 1) = m + 1 + 1 by omega, Nat.mul_succ]
        rw [Nat.mul_add, Nat.mul_left_comm C 2, Nat.mul_left_comm C 2, Nat.mul_succ] at hs
        rw [Nat.mul_assoc] at hl hr
        rw [treeSum_split _ ht, Nat.mul_assoc]
        have := h m ht
        omega
      · rw [show m = 1 by omega, treeSum_leaf _ (by decide)]
        simp [Nat.mul_comm]
  by_cases hn : n = 0
  · simp [hn, treeSum_leaf _ (show 0 < 2 by decide)]
  exact (Nat.le_add_right _ _).trans (aux n (by omega))

/-- Joint bound for a cost measured in gates or random words. -/
structure Bounds (cost : ℕ → ℕ → ℕ) (C : ℕ) : Prop where
  /-- Uniform upper bound. -/
  upper : ∀ n k, cost n k ≤ C * ksRounds k * n ^ 2
  /-- A single root already pays a quadratic cost at every width. -/
  lower : ∀ n k, 2 ≤ n → ksRounds k * n ^ 2 ≤ 2 * cost n k

variable {f : ℕ → ℕ → ℕ} {C : ℕ}

/-- Replace the number of rounds by a bound in terms of the word width. -/
theorem Bounds.le (h : Bounds f C) (n k : ℕ) :
    f n k ≤ C * n ^ 2 * (Nat.clog 2 k + 1) := by
  have hr : ksRounds k ≤ Nat.clog 2 k + 1 := by
    have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
    unfold ksRounds
    omega
  rw [Nat.mul_right_comm]
  exact (h.upper n k).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))

/-- Growth with the share count at a fixed width. -/
theorem Bounds.quadratic (h : Bounds f C) (k : ℕ) :
    IsThetaAtTop (fun n => f n k) (fun n => n ^ 2) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  exact ⟨⟨C * ksRounds k, 0, fun n _ => h.upper n k⟩, ⟨2, 2, fun n hn =>
    (Nat.le_mul_of_pos_left _ (one_le_ksRounds k)).trans (h.lower n k hn)⟩⟩

/-- Growth with the width at a fixed share count of at least two. -/
theorem Bounds.logarithmic (h : Bounds f C) (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (f n) (fun k => Nat.log 2 k) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  refine ⟨⟨C * 2 * n ^ 2, 2, fun k hk => (h.upper _ _).trans ?_⟩, ⟨4, 0, fun k _ => ?_⟩⟩
  · rw [Nat.mul_right_comm (C * 2), Nat.mul_assoc C 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ksRounds_le k hk))
  · have hp : 0 < n ^ 2 := by positivity
    have := (Nat.le_mul_of_pos_right _ hp).trans (h.lower n k hn)
    have := log_le_ksRounds k
    omega

/-- Cost of the adder alone, including its supplied zero. -/
theorem add_bounds (n k : ℕ) (hn : 2 ≤ n) :
    6 * ksRounds k * n ^ 2 ≤ ksAddGates n (ksRounds k) + 1 ∧
    ksAddGates n (ksRounds k) + 1 ≤ 9 * ksRounds k * n ^ 2 - 2 * (n * (n - 1)) := by
  have e : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have p := ISW.pairs_count n
  rw [CGV.pairs_length] at p
  have := pairs n
  have h₁ := Nat.mul_le_mul_left (ksRounds k - 1)
    (show 6 * n ^ 2 ≤ 9 * n ^ 2 - 3 * n by omega)
  have h₂ := Nat.mul_le_mul_left (ksRounds k - 1)
    (show 9 * n ^ 2 - 3 * n ≤ 9 * n ^ 2 by omega)
  have e₁ (a : ℕ) : a * ksRounds k * n ^ 2 = a * n ^ 2 + (ksRounds k - 1) * (a * n ^ 2) := by
    rw [Nat.add_comm (a * n ^ 2), ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (one_le_ksRounds k)]
    ring
  rw [ksAddGates_eq, e₁, e₁ 9]
  omega

/-- The tape of both refreshes and the adder fits in two words per squared share per round. -/
theorem word_bounds (n k : ℕ) (hn : 2 ≤ n) :
    ksRounds k * n ^ 2 ≤ 2 * words k n ∧ words k n ≤ 2 * ksRounds k * n ^ 2 := by
  have e : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have p := pairs n
  have hr := one_le_ksRounds k
  let q := n * (n - 1) / 2
  have e₁ : n ^ 2 ≤ 4 * q := by unfold q; omega
  have e₂ : 2 * q ≤ n ^ 2 := by unfold q; omega
  rw [words_eq]
  constructor
  · calc
      _ ≤ ksRounds k * (4 * q) := Nat.mul_le_mul_left _ e₁
      _ = (4 * ksRounds k) * q := by ring
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · calc
      _ ≤ 4 * ksRounds k * q := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ksRounds k * (2 * q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e₂

/-- Gate bounds for the recursive conversion. -/
theorem gateBounds : Bounds (fun n k => (recA2B n k).size) 18 := by
  constructor
  · intro n k
    rw [recA2B_size, recA2BGates, show 18 * ksRounds k = 2 * (9 * ksRounds k) by omega]
    apply treeSum_le
    intro i hi
    have := add_bounds i k hi
    have p : 2 * (i * (i - 1)) ≤ 9 * ksRounds k * i ^ 2 :=
      Nat.mul_le_mul (by have := one_le_ksRounds k; omega)
        (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    unfold gates
    omega
  · intro n k hn
    rw [recA2B_size_split _ _ hn, gates]
    have := (add_bounds n k hn).1
    rw [Nat.mul_assoc] at this
    omega

/-- Random word bounds for the recursive conversion. -/
theorem wordBounds : Bounds (fun n k => (recA2B n k).randCount) 4 := by
  constructor
  · intro n k
    rw [recA2B_randCount, recA2BRand, show 4 * ksRounds k = 2 * (2 * ksRounds k) by omega]
    exact treeSum_le (fun i hi => (word_bounds i k hi).2) n
  · intro n k hn
    rw [recA2B_randCount_split _ _ hn]
    have := (word_bounds n k hn).1
    omega

end Rec

/-- A uniform gate bound for every share count and word width. -/
theorem recA2B_size_le (n k : ℕ) :
    (recA2B n k).size ≤ 18 * n ^ 2 * (Nat.clog 2 k + 1) := Rec.gateBounds.le n k

/-- A uniform tape bound for every share count and word width. -/
theorem recA2B_randCount_le (n k : ℕ) :
    (recA2B n k).randCount ≤ 4 * n ^ 2 * (Nat.clog 2 k + 1) := Rec.wordBounds.le n k

/-- The gate cost is quadratic in shares at every fixed width. -/
theorem recA2B_size_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (recA2B n k).size) (fun n => n ^ 2) := Rec.gateBounds.quadratic k

/-- The random word cost is quadratic in shares at every fixed width. -/
theorem recA2B_randCount_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (recA2B n k).randCount) (fun n => n ^ 2) := Rec.wordBounds.quadratic k

/-- The gate cost is logarithmic in width for at least two shares. -/
theorem recA2B_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recA2B n k).size) (fun k => Nat.log 2 k) :=
  Rec.gateBounds.logarithmic n hn

/-- The random word cost is logarithmic in width for at least two shares. -/
theorem recA2B_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recA2B n k).randCount) (fun k => Nat.log 2 k) :=
  Rec.wordBounds.logarithmic n hn

end Masking.PINIConv
