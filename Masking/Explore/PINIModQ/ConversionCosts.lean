/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.A2B
public import Masking.Explore.PINIModQ.Costs
public import Masking.Explore.PINIConv.KSBounds

/-!
# Conversion cost and the price of the modulus

The conversion needs one Boolean sharing per input word. Each addition
uses two compact prefix calls, one difference refresh and one selection
product. All additions share the initial zero gate.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv PINIJoined

/-- Exact gate count for all parameters. -/
theorem a2bQ_size_eq (n k q : ℕ) :
    (a2bQ n k q).size = (n - 1) * (16 * n ^ 2 + 5 * n + 1 +
      (ksRounds k - 1) * (2 * (7 * n ^ 2 - 2 * n))) + 1 := by
  rw [(a2bQ_cost n k q).1, foldGates, reduceGates_eq, prefixGates]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    ring

/-- Exact random word count for all parameters. -/
theorem a2bQ_randCount_eq (n k q : ℕ) :
    (a2bQ n k q).randCount =
      (n - 1) * (n + 6 * ksRounds k * (n * (n - 1) / 2)) := by
  rw [(a2bQ_cost n k q).2, foldRand, reduceRand_eq, prefixRand,
    ksAddRand_eq _ _ (one_le_ksRounds k), Nat.add_assoc (n - 1), ← Nat.add_mul]
  have := one_le_ksRounds k
  rw [show 3 * ksRounds k - 1 + (3 * ksRounds k + 1) = 6 * ksRounds k by omega]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    ring

/-- Exact excess gates over the prefix conversion for the word modulus. -/
theorem a2bQ_size_difference (n k q : ℕ) :
    (a2bQ n k q).size = (ksCgvA2B n k).size +
      (n - 1) * (10 * n ^ 2 + 2 * n + (ksRounds k - 1) * (5 * n ^ 2 - n)) := by
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  rw [a2bQ_size_eq, ksCgvA2B_size_eq,
    show 2 * (7 * n ^ 2 - 2 * n) = (9 * n ^ 2 - 3 * n) + (5 * n ^ 2 - n) by omega]
  ring

/-- Each of the `n - 1` additions pays for one reduction in random words. -/
theorem a2bQ_randCount_difference (n k q : ℕ) :
    (a2bQ n k q).randCount = (ksCgvA2B n k).randCount +
      (n - 1) * ((3 * ksRounds k + 1) * (n * (n - 1) / 2)) := by
  have := one_le_ksRounds k
  rw [a2bQ_randCount_eq, ksCgvA2B_randCount_eq, ← Nat.mul_add, Nat.add_assoc n,
    ← Nat.add_mul, show 3 * ksRounds k - 1 + (3 * ksRounds k + 1) = 6 * ksRounds k by omega]

/-- The upper bounds count the initial constant even for the empty sharing. -/
theorem a2bQ_round_upper (n k q : ℕ) :
    (a2bQ n k q).size ≤ 22 * n ^ 3 * ksRounds k + 1 ∧
    (a2bQ n k q).randCount ≤ 4 * n ^ 3 * ksRounds k := by
  rw [a2bQ_size_eq, a2bQ_randCount_eq]
  by_cases hn : n = 0
  · simp [hn]
  have sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have pair : n * (n - 1) ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  constructor
  · apply Nat.add_le_add_right
    calc
      _ ≤ n * (22 * n ^ 2 * ksRounds k) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (rounds_bound k (by omega) (by omega))
      _ = _ := by ring
  · have step : n + 6 * ksRounds k * (n * (n - 1) / 2) ≤ 4 * n ^ 2 * ksRounds k := by
      rw [Nat.mul_right_comm 6, show 4 * n ^ 2 = n ^ 2 + 3 * n ^ 2 by omega, Nat.add_mul]
      exact Nat.add_le_add (sq.trans (Nat.le_mul_of_pos_right _ (one_le_ksRounds k)))
        (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.mul_le_mul (Nat.sub_le _ _) step).trans_eq (by ring)

/-- The gate count is at most cubic in the shares and logarithmic in the width. -/
theorem a2bQ_size_le (n k q : ℕ) :
    (a2bQ n k q).size ≤ 22 * n ^ 3 * (Nat.clog 2 k + 1) + 1 :=
  (a2bQ_round_upper n k q).1.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k)) _)

/-- The full tape has at most four times the cubic term per round. -/
theorem a2bQ_randCount_le (n k q : ℕ) :
    (a2bQ n k q).randCount ≤ 4 * n ^ 3 * (Nat.clog 2 k + 1) :=
  (a2bQ_round_upper n k q).2.trans (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))

/-- Both costs have a cubic lower estimate at every width and at least two shares. -/
theorem a2bQ_round_lower (n k q : ℕ) (hn : 2 ≤ n) :
    n ^ 3 * ksRounds k ≤ (a2bQ n k q).size ∧
    n ^ 3 * ksRounds k ≤ 2 * (a2bQ n k q).randCount := by
  have sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have pred : n ≤ 2 * (n - 1) := by omega
  have pair : n ^ 2 ≤ 6 * (n * (n - 1) / 2) := by
    have := iswGates_add n
    rw [iswGates, ← pow_two] at this
    have h : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    omega
  have h : n ^ 3 * ksRounds k ≤ 2 * (n - 1) * (n ^ 2 * ksRounds k) := by
    rw [pow_succ', Nat.mul_assoc n]
    exact Nat.mul_le_mul_right _ pred
  rw [a2bQ_size_eq, a2bQ_randCount_eq]
  constructor
  · have init : 2 * n ^ 2 * ksRounds k =
        2 * n ^ 2 + (ksRounds k - 1) * (2 * n ^ 2) := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (one_le_ksRounds k),
        Nat.mul_comm]
    apply h.trans
    rw [Nat.mul_comm 2 (n - 1), Nat.mul_assoc, ← Nat.mul_assoc 2, init]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
      (Nat.mul_le_mul_left _ (by omega)))) (Nat.le_add_right _ _)
  · rw [← Nat.mul_assoc, Nat.mul_right_comm 6]
    exact h.trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ pair).trans (Nat.le_add_left _ _)))

/-- At fixed `q` and `n ≥ 2`, the gate count grows logarithmically in the width. -/
theorem a2bQ_size_isThetaAtTop (n q : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (a2bQ n k q).size) (fun k => Nat.log 2 k) := by
  apply isThetaAtTop_of_ksRounds _ (22 * n ^ 3 + 1)
  intro k _
  have lo := (a2bQ_round_lower n k q hn).1
  have hi := (a2bQ_round_upper n k q).1
  have := Nat.le_mul_of_pos_left (ksRounds k) (show 0 < n ^ 3 by positivity)
  have := one_le_ksRounds k
  rw [Nat.add_mul, Nat.one_mul]
  constructor <;> omega

/-- At fixed `q` and `n ≥ 2`, the tape length grows logarithmically in the width. -/
theorem a2bQ_randCount_isThetaAtTop (n q : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (a2bQ n k q).randCount) (fun k => Nat.log 2 k) := by
  apply isThetaAtTop_of_ksRounds _ (4 * n ^ 3)
  intro k _
  exact ⟨(Nat.le_mul_of_pos_left _ (show 0 < n ^ 3 by positivity)).trans
    (a2bQ_round_lower n k q hn).2, (a2bQ_round_upper n k q).2⟩

/-- At fixed width the gate count grows cubically in the share count. -/
theorem a2bQ_size_cubic (k q : ℕ) :
    IsThetaAtTop (fun n => (a2bQ n k q).size) (fun n => n ^ 3) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨22 * ksRounds k + 1, 1, fun n hn => (a2bQ_round_upper n k q).1.trans ?_⟩
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn) _
  · refine ⟨1, 2, fun n hn => ?_⟩
    rw [one_mul]
    exact (Nat.le_mul_of_pos_right _ (one_le_ksRounds k)).trans (a2bQ_round_lower n k q hn).1

/-- At fixed width the tape length grows cubically in the share count. -/
theorem a2bQ_randCount_cubic (k q : ℕ) :
    IsThetaAtTop (fun n => (a2bQ n k q).randCount) (fun n => n ^ 3) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨4 * ksRounds k, 0, fun n _ => ?_⟩
    rw [Nat.mul_right_comm]
    exact (a2bQ_round_upper n k q).2
  · exact ⟨2, 2, fun n hn => (Nat.le_mul_of_pos_right _ (one_le_ksRounds k)).trans
      (a2bQ_round_lower n k q hn).2⟩

end Masking.PINIModQ
