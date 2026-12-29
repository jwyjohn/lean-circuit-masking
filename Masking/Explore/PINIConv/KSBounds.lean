/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSConversion
public import Masking.Explore.PINIConv.KSCost
public import Masking.Complexity.Asymptotics

/-!
# Exact cost and growth of the prefix conversion

The conversion makes one Boolean sharing per arithmetic share. It supplies a
single zero wire to the resharings and additions. An addition uses it in the
constant sharing when `n ≥ 2` and `k ≥ 4`. For two or more shares the gate
count and the random word count both grow logarithmically with the word width.
-/

@[expose] public section

namespace Masking.PINIConv

/-- The cost of resharing and adding, excluding the shared zero gate. -/
theorem ksCgvGates_eq (n k : ℕ) :
    ksCgvGates n k = (n - 1) * (2 * n + ksAddGates n (ksRounds k)) := by
  cases n with
  | zero => simp [ksCgvGates]
  | succ n =>
    rw [ksCgvGates, Nat.add_sub_cancel]
    ring

/-- Random words for the resharings and for all the ISW multiplications. -/
theorem ksCgvRand_eq (n k : ℕ) :
    ksCgvRand n k = (n - 1) * (n + (3 * ksRounds k - 1) * (n * (n - 1) / 2)) := by
  rw [ksCgvRand, ksAddRand_eq n _ (one_le_ksRounds k)]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    ring

/-- Closed gate count for the whole conversion. -/
theorem ksCgvA2B_size_eq (n k : ℕ) :
    (ksCgvA2B n k).size =
      (n - 1) * (6 * n ^ 2 + 3 * n + 1 + (ksRounds k - 1) * (9 * n ^ 2 - 3 * n)) + 1 := by
  rw [ksCgvA2B_size, ksCgvGates_eq, ksAddGates_eq]
  ring

/-- Closed random word count for the whole conversion. -/
theorem ksCgvA2B_randCount_eq (n k : ℕ) :
    (ksCgvA2B n k).randCount =
      (n - 1) * (n + (3 * ksRounds k - 1) * (n * (n - 1) / 2)) :=
  (ksCgvA2B_randCount n k).trans (ksCgvRand_eq n k)

/-- The gate count is at most cubic in the share count and logarithmic in the width. -/
theorem ksCgvA2B_size_le (n k : ℕ) :
    (ksCgvA2B n k).size ≤ 11 * n ^ 3 * (Nat.clog 2 k + 1) + 1 := by
  rw [ksCgvA2B_size, ksCgvGates_eq]
  by_cases hn : n = 0
  · simp [hn]
  have h := ksSecAdd_size_le n k (by omega)
  rw [ksSecAdd_size] at h
  have hn' : n ≤ n ^ 2 * (Nat.clog 2 k + 1) :=
    (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_right _ (by omega))
  apply Nat.add_le_add_right
  calc
    _ ≤ n * (11 * (n ^ 2 * (Nat.clog 2 k + 1))) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by rw [Nat.mul_assoc 9] at h; omega)
    _ = _ := by ring

private theorem growth (f : ℕ → ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hf : ∀ k, f k = a + b * (ksRounds k - 1)) :
    IsThetaAtTop f (fun k => Nat.log 2 k) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨(a + b) * 2, 2, fun k hk => ?_⟩
    rw [hf, Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left (a + b) (ksRounds_le k hk))
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (one_le_ksRounds k))
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · refine ⟨2, 0, fun k _ => ?_⟩
    rw [hf]
    have := Nat.le_mul_of_pos_left (ksRounds k - 1) hb
    exact (log_le_ksRounds k).trans (by omega)

/-- At a fixed share count of at least two, the gate count has order log k. -/
theorem ksCgvA2B_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksCgvA2B n k).size) (fun k => Nat.log 2 k) := by
  have h : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  refine growth _ ((n - 1) * (6 * n ^ 2 + 3 * n + 1) + 1)
    ((n - 1) * (9 * n ^ 2 - 3 * n)) (by omega) (Nat.mul_pos (by omega) (by omega)) ?_
  intro k
  rw [ksCgvA2B_size_eq]
  ring

/-- At a fixed share count of at least two, the random word count has order log k. -/
theorem ksCgvA2B_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksCgvA2B n k).randCount) (fun k => Nat.log 2 k) := by
  have h : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  let p := n * (n - 1) / 2
  have hp : 0 < p := by unfold p; omega
  refine growth _ ((n - 1) * (n + 2 * p)) ((n - 1) * (3 * p))
    (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) ?_
  intro k
  have := one_le_ksRounds k
  rw [ksCgvA2B_randCount_eq, show 3 * ksRounds k - 1 = 2 + 3 * (ksRounds k - 1) by omega]
  unfold p
  ring

end Masking.PINIConv
