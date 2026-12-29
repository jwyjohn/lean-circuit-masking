/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TreeCost
public import Masking.Explore.PINIConv.RecChain

/-!
# Growth and comparison with the modular fold

The extra gate and random word costs at a split increase with the
block size. The fold pays the full size increment at each addition.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv

/-- Extra gates at a split relative to the ordinary prefix conversion. -/
def extraGates (k n : ℕ) : ℕ :=
  10 * n ^ 2 + 2 * n + (ksRounds k - 1) * (5 * n ^ 2 - n)

/-- The two trees differ by the sum of the local increments. -/
theorem recA2BQ_size_difference (n k q : ℕ) :
    (recA2BQ n k q).size = (recA2B n k).size + Rec.treeSum (extraGates k) n := by
  rw [(recA2BQ_cost n k q).1, recA2B_size]
  apply treeSum_plus (f := (treeAdder k 0).nodeGates) (g := Rec.gates k)
  intro i
  have : i ≤ i ^ 2 := Nat.le_self_pow (by decide) _
  have a := Rec.gates_eq k i
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3, Nat.add_mul 8, Nat.mul_assoc 9] at a
  have v := congrArg ((ksRounds k - 1) * ·) (Nat.sub_add_cancel (show i ≤ 5 * i ^ 2 by omega))
  have w := congrArg ((ksRounds k - 1) * ·) (Nat.sub_add_cancel (show 2 * i ≤ 7 * i ^ 2 by omega))
  rw [Nat.mul_add, Nat.mul_left_comm _ 5] at v
  rw [Nat.mul_add, Nat.mul_left_comm _ 2, Nat.mul_left_comm (ksRounds k - 1) 7] at w
  rw [treeGates_eq, extraGates, Nat.mul_left_comm (ksRounds k - 1) 2]
  omega

/-- Upper and lower estimates in terms of prefix rounds for each cost. -/
theorem recA2BQ_bounds (q : ℕ) :
    Rec.Bounds (fun n k => (recA2BQ n k q).size) 38 ∧
    Rec.Bounds (fun n k => (recA2BQ n k q).randCount) 8 := by
  refine ⟨⟨fun n k => ?_, fun n k hn => ?_⟩, ⟨fun n k => ?_, fun n k hn => ?_⟩⟩
  · rw [(recA2BQ_cost n k q).1, recA2BQGates, show 38 * ksRounds k = 2 * (19 * ksRounds k) by omega]
    apply Rec.treeSum_le
    intro i hi
    have : 2 * i ≤ i ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hi
    rw [treeGates_eq, Nat.mul_right_comm 19]
    exact rounds_bound k (by omega) (by omega)
  · rw [recA2BQ_size_difference]
    exact (Rec.gateBounds.lower n k hn).trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  · rw [recA2BQ_randCount_double, show 8 * ksRounds k * n ^ 2 = 2 * (4 * ksRounds k * n ^ 2) by ring]
    exact Nat.mul_le_mul_left 2 (Rec.wordBounds.upper n k)
  · rw [recA2BQ_randCount_double]
    have := Rec.wordBounds.lower n k hn
    omega

/-- Gate bound for arbitrary widths, share counts and moduli. -/
theorem recA2BQ_size_le (n k q : ℕ) :
    (recA2BQ n k q).size ≤ 38 * n ^ 2 * (Nat.clog 2 k + 1) :=
  (recA2BQ_bounds q).1.le n k

/-- Random word bound for arbitrary widths, share counts and moduli. -/
theorem recA2BQ_randCount_le (n k q : ℕ) :
    (recA2BQ n k q).randCount ≤ 8 * n ^ 2 * (Nat.clog 2 k + 1) :=
  (recA2BQ_bounds q).2.le n k

/-- Gates grow quadratically in the share count at fixed width. -/
theorem recA2BQ_size_quadratic (k q : ℕ) :
    IsThetaAtTop (fun n => (recA2BQ n k q).size) (fun n => n ^ 2) :=
  (recA2BQ_bounds q).1.quadratic k

/-- The tape grows quadratically in the share count at fixed width. -/
theorem recA2BQ_randCount_quadratic (k q : ℕ) :
    IsThetaAtTop (fun n => (recA2BQ n k q).randCount) (fun n => n ^ 2) :=
  (recA2BQ_bounds q).2.quadratic k

/-- Gate growth in width at fixed share count. -/
theorem recA2BQ_size_isThetaAtTop (n q : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recA2BQ n k q).size) (fun k => Nat.log 2 k) :=
  (recA2BQ_bounds q).1.logarithmic n hn

/-- Tape growth in width at fixed share count. -/
theorem recA2BQ_randCount_isThetaAtTop (n q : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (recA2BQ n k q).randCount) (fun k => Nat.log 2 k) :=
  (recA2BQ_bounds q).2.logarithmic n hn

private theorem tree_le_root {f : ℕ → ℕ} (mono : Monotone f) (n : ℕ) :
    Rec.treeSum f n ≤ (n - 1) * f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split _ hn]
      have bound (i : ℕ) (hi : i < n) :=
        (ih i hi).trans (Nat.mul_le_mul_left _ (mono hi.le))
      refine (Nat.add_le_add_right (Nat.add_le_add (bound (n / 2) (by omega))
        (bound (n - n / 2) (by omega))) _).trans_eq ?_
      rw [← Nat.add_mul, ← Nat.succ_mul, show (n / 2 - 1 + (n - n / 2 - 1)).succ = n - 1 by omega]
    · rw [Rec.treeSum_leaf _ (by omega)]
      exact Nat.zero_le _

private theorem extra_mono (k : ℕ) : Monotone (extraGates k) := by
  intro i j hij
  have sq := Nat.pow_le_pow_left hij 2
  have diff : i ^ 2 + j ≤ j ^ 2 + i := by
    have h := Nat.mul_le_mul hij (Nat.sub_le_sub_right hij 1)
    rw [Nat.mul_sub, Nat.mul_sub j, Nat.mul_one, Nat.mul_one, ← pow_two, ← pow_two] at h
    have : i ≤ i ^ 2 := Nat.le_self_pow (by decide) _
    have : j ≤ j ^ 2 := Nat.le_self_pow (by decide) _
    omega
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

/-- Leaves save the initial zero gate. At two shares the gate counts tie. -/
theorem recA2BQ_size_lt_a2bQ_iff (n k q : ℕ) :
    (recA2BQ n k q).size < (a2bQ n k q).size ↔ n ≠ 2 := by
  rw [recA2BQ_size_difference, a2bQ_size_difference]
  by_cases h : n = 2
  · subst n
    have h₀ := (recA2B_size_lt_ksCgvA2B_iff 2 k).not.mpr (not_not.mpr rfl)
    simp [Rec.treeSum, extraGates, h₀]
  exact iff_of_true (Nat.add_lt_add_of_lt_of_le ((recA2B_size_lt_ksCgvA2B_iff n k).mpr h)
    (tree_le_root (extra_mono k) n)) h

/-- The modular tree saves random words exactly from three shares on. -/
theorem recA2BQ_randCount_lt_a2bQ_iff (n k q : ℕ) :
    (recA2BQ n k q).randCount < (a2bQ n k q).randCount ↔ 3 ≤ n := by
  by_cases h : 3 ≤ n
  · rw [recA2BQ_randCount_double, two_mul, a2bQ_randCount_difference]
    have mono : Monotone (Rec.words k) := by
      intro i j hij
      rw [Rec.words_eq, Rec.words_eq]
      exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.mul_le_mul hij
        (Nat.sub_le_sub_right hij 1)))
    have bound := tree_le_root mono n
    rw [Rec.words_eq] at bound
    exact iff_of_true (Nat.add_lt_add_of_lt_of_le ((recA2B_randCount_lt_ksCgvA2B_iff n k).mpr h)
      bound) h
  rw [(recA2BQ_cost n k q).2, a2bQ_randCount_eq]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
    simp [recA2BQRand, Rec.treeSum, treeWords_eq]
  omega

end Masking.PINIModQ
