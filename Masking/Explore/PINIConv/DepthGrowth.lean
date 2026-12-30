/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthMasks
public import Masking.Explore.PINIJoined.PrefixBounds

/-!
# Nonlinear depth at arbitrary shares and widths

A2B has a balanced split. B2A uses a mask subtree with one fewer
share and an extra addition. Both counts have logarithmic growth
in each parameter when the other parameter is fixed and there is
at least one split.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

/-- The actual circuit depths at an internal node. -/
theorem split (n k : ℕ) (hn : 2 ≤ n) :
    let step := fun (f : ∀ n k, Rec.Circuit n k) q =>
      (f n k).depth nonlinearCost =
        max ((f (n/2) k).depth nonlinearCost) ((f (n-n/2) k).depth nonlinearCost) + q
    step recA2B (original k) ∧ step xorRecA2B (linear k) ∧
    step piniRecA2B (linear k) ∧ step sparseRecA2B (linear k) ∧
    (piniRecB2A n k).depth nonlinearCost =
      (piniRecA2B (n-1) k).depth nonlinearCost + linear k := by
  simp only [recA2B_nonlinearDepth, xorRecA2B_nonlinearDepth, piniRecA2B_nonlinearDepth,
    sparseRecA2B_nonlinearDepth, piniRecB2A_nonlinearDepth, mask, hn, ↓reduceIte]
  exact ⟨midpoint _ hn, midpoint _ hn, midpoint _ hn, midpoint _ hn, trivial⟩

private theorem pred_pow {h : ℕ} (hh : 2 ≤ h) : Nat.clog 2 (2^h - 1) = h := by
  have := Nat.clog_mono_right 2 (Nat.sub_le (2^h) 1)
  rw [Nat.clog_pow _ _ (by decide)] at this
  have two : 2 ≤ 2^(h-1) := Nat.le_self_pow (by omega) _
  have q : 2^h = 2^(h-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have lo := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2^(h-1) < 2^h-1 by omega)
  omega

/-- All five closed forms on powers of two, including heights zero and one. -/
theorem powers (h k : ℕ) :
    (recA2B (2^h) k).depth nonlinearCost = h * original k ∧
    (xorRecA2B (2^h) k).depth nonlinearCost = h * linear k ∧
    (piniRecA2B (2^h) k).depth nonlinearCost = h * linear k ∧
    (sparseRecA2B (2^h) k).depth nonlinearCost = h * linear k ∧
    (piniRecB2A (2^h) k).depth nonlinearCost =
      (if h ≤ 1 then h else h + 1) * linear k := by
  simp only [recA2B_nonlinearDepth, xorRecA2B_nonlinearDepth, piniRecA2B_nonlinearDepth,
    sparseRecA2B_nonlinearDepth, piniRecB2A_nonlinearDepth, Nat.clog_pow 2 h (by decide),
    true_and, mask]
  by_cases hh : 2 ≤ h
  · have hp : 2 ≤ 2^h := Nat.le_self_pow (by omega) _
    rw [ite_eq_left hp, ite_eq_right (by omega), pred_pow hh, Nat.succ_mul]
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> norm_num

/-- Direct and XOR-refresh trees have equal nonlinear depth. They save
nonlinear depth over the original exactly for `2 ≤ n ∧ 6 ≤ k`. -/
theorem comparison (n k : ℕ) :
    (piniRecA2B n k).depth nonlinearCost = (xorRecA2B n k).depth nonlinearCost ∧
    (sparseRecA2B n k).depth nonlinearCost = (piniRecA2B n k).depth nonlinearCost ∧
    (piniRecA2B n k).depth nonlinearCost + Nat.clog 2 n * (ksRounds k - 2) =
      (recA2B n k).depth nonlinearCost ∧
    ((piniRecA2B n k).depth nonlinearCost < (recA2B n k).depth nonlinearCost ↔
      2 ≤ n ∧ 6 ≤ k) := by
  rw [piniRecA2B_nonlinearDepth, xorRecA2B_nonlinearDepth, sparseRecA2B_nonlinearDepth,
    recA2B_nonlinearDepth, ← Nat.mul_add]
  have eq : linear k + (ksRounds k - 2) = original k := by unfold linear original; omega
  refine ⟨rfl,rfl,congrArg _ eq,?_⟩
  by_cases hn : 2 ≤ n
  · rw [Nat.mul_lt_mul_left (Nat.clog_pos (by decide : 1 < 2) hn)]
    have := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (x := k-1) (y := 2)
    norm_num at this
    unfold linear original ksRounds
    omega
  simp [hn, Nat.clog_of_right_le_one (by omega : n ≤ 1)]

/-- Common bounds within a factor of four of the tree height times the round count. -/
def Range (n k d : ℕ) : Prop :=
  Nat.clog 2 n * ksRounds k ≤ d ∧ d ≤ 4 * Nat.clog 2 n * ksRounds k

private theorem range (n k : ℕ) :
    Range n k (Nat.clog 2 n * original k) ∧
    Range n k (Nat.clog 2 n * linear k) ∧ Range n k (mask n k) := by
  have r := one_le_ksRounds k
  have le : linear k ≤ 2 * ksRounds k := by unfold linear; omega
  have h : ksRounds k ≤ linear k := Nat.le_succ _
  have low : linear k ≤ original k := le_max_left _ _
  have up : original k ≤ 4 * ksRounds k := by unfold original; omega
  have h1 := Nat.mul_le_mul_left (Nat.clog 2 n) h
  have h2 := Nat.mul_le_mul_left (Nat.clog 2 n) low
  have h3 := Nat.mul_le_mul_left (Nat.clog 2 n) up
  rw [← Nat.mul_assoc, Nat.mul_comm _ 4] at h3
  refine ⟨⟨h1.trans h2,h3⟩,⟨h1,h2.trans h3⟩,?_⟩
  unfold Range mask
  split
  next hn =>
    have pos := Nat.clog_pos (by decide : 1 < 2) hn
    have l : Nat.clog 2 n ≤ Nat.clog 2 (n-1) + 1 := by
      by_cases h : n = 2
      · subst n; decide
      rw [Nat.clog_of_two_le (by decide) hn]
      exact Nat.succ_le_succ (Nat.clog_mono_right _ (by omega))
    have u := Nat.clog_mono_right 2 (Nat.sub_le n 1)
    rw [← Nat.succ_mul]
    refine ⟨Nat.mul_le_mul l h, ?_⟩
    exact (Nat.mul_le_mul (show Nat.clog 2 (n-1) + 1 ≤ 2 * Nat.clog 2 n by omega) le).trans
      (le_of_eq (by ring))
  next hn => simp [Nat.clog_of_right_le_one (by omega : n ≤ 1)]

/-- Exact growth in the two parameters and an explicit bound at every pair. -/
structure Growth (f : ∀ n k, Rec.Circuit n k) : Prop where
  /-- A bound in terms of the two ceiling logarithms. -/
  bound : ∀ n k, (f n k).depth nonlinearCost ≤ 4 * Nat.clog 2 n * (Nat.clog 2 k + 1)
  /-- Fixed width. -/
  shares : ∀ k, IsThetaAtTop (fun n => (f n k).depth nonlinearCost) (Nat.log 2)
  /-- Fixed nontrivial share count. -/
  width : ∀ n, 2 ≤ n → IsThetaAtTop (fun k => (f n k).depth nonlinearCost) (Nat.log 2)

private theorem growth_of_range (f : ∀ n k, Rec.Circuit n k)
    (h : ∀ n k, Range n k ((f n k).depth nonlinearCost)) : Growth f := by
  refine ⟨fun n k => (h n k).2.trans
    (Nat.mul_le_mul_left _ (PINIJoined.ksRounds_le_clog_succ k)), fun k => ?_, fun n hn => ?_⟩
  · rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
    refine ⟨⟨8 * ksRounds k, 2, fun n hn => (h n k).2.trans ?_⟩, ⟨1, 0, fun n _ => ?_⟩⟩
    · have le : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
      have := Nat.log_pos (by decide : 1 < 2) hn
      rw [Nat.mul_right_comm 8]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [one_mul]
    exact (Nat.log_le_clog _ _).trans
      ((Nat.le_mul_of_pos_right _ (one_le_ksRounds k)).trans (h n k).1)
  · rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
    refine ⟨⟨4 * Nat.clog 2 n * 2, 2, fun k hk => (h n k).2.trans ?_⟩,
      ⟨2, 0, fun k _ => ?_⟩⟩
    · rw [Nat.mul_assoc (4 * Nat.clog 2 n) 2]
      exact Nat.mul_le_mul_left _ (ksRounds_le k hk)
    exact (log_le_ksRounds k).trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _
      (Nat.clog_pos (by decide : 1 < 2) hn)).trans (h n k).1))

/-- The same logarithmic orders hold for all five builders. -/
theorem growth : Growth recA2B ∧ Growth xorRecA2B ∧ Growth piniRecA2B ∧
    Growth sparseRecA2B ∧ Growth piniRecB2A := by
  refine ⟨growth_of_range _ ?_, growth_of_range _ ?_, growth_of_range _ ?_,
    growth_of_range _ ?_, growth_of_range _ ?_⟩
  · intro n k; rw [recA2B_nonlinearDepth]; exact (range n k).1
  · intro n k; rw [xorRecA2B_nonlinearDepth]; exact (range n k).2.1
  · intro n k; rw [piniRecA2B_nonlinearDepth]; exact (range n k).2.1
  · intro n k; rw [sparseRecA2B_nonlinearDepth]; exact (range n k).2.1
  · intro n k; rw [piniRecB2A_nonlinearDepth]; exact (range n k).2.2

end Masking.PINIConv.Depth
