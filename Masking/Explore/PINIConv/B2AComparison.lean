/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2ACost
public import Masking.Gadgets.Coron17.HighOrder

/-!
# Width limits for a strict saving over the recursive B2A conversions

Both costs are affine in the number of prefix rounds after the first.
Solve the strict inequality for the round count and then for the width.
The gate comparison cancels one constant gate on both sides.
-/

@[expose] public section

namespace Masking.PINIConv

open Asymptotics Filter

namespace B2A

/-- Widths for which the cost stays strictly below `limit`. The first
round costs `initial` and each further round costs `step`. -/
def WidthFits (initial step limit k : ℕ) : Prop :=
  initial < limit ∧ (step = 0 ∨ k ≤ 2 ^ ((limit - initial - 1) / step + 1) + 1)

/-- A strict cost comparison gives an inclusive upper limit on the word width. -/
theorem widthFits_iff (initial step limit k : ℕ) :
    WidthFits initial step limit k ↔ initial + (ksRounds k - 1) * step < limit := by
  by_cases h : step = 0
  · simp [WidthFits, h]
  have hk (q : ℕ) : k ≤ 2 ^ (q + 1) + 1 ↔ ksRounds k - 1 ≤ q := by
    rw [show k ≤ 2 ^ (q + 1) + 1 ↔ k - 1 ≤ 2 ^ (q + 1) by omega,
      ← Nat.clog_le_iff_le_pow (by decide : 1 < 2), ksRounds]
    omega
  rw [WidthFits, or_iff_right h, hk, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
  omega

/-- Additional gates for one further prefix round across the whole fold. -/
def gateStep (n : ℕ) : ℕ := (n - 1) * (9 * n ^ 2 - 3 * n)

/-- Additional random words for one further prefix round across the whole fold. -/
def randStep (n : ℕ) : ℕ := (n - 1) * (3 * (n * (n - 1) / 2))

private theorem gates (n k : ℕ) :
    ksB2AGates n k = ksB2AGates n 1 + (ksRounds k - 1) * gateStep n := by
  have f (w : ℕ) := Nat.add_right_cancel ((ksB2A_size n w).symm.trans (ksB2A_size_eq n w))
  rw [f k, f 1, show ksRounds 1 = 1 by decide, gateStep, Nat.sub_self, zero_mul]
  ring

private theorem rands (n k : ℕ) :
    ksB2ARand n k = ksB2ARand n 1 + (ksRounds k - 1) * randStep n := by
  have f (w : ℕ) := (ksB2A_randCount n w).symm.trans (ksB2A_randCount_eq n w)
  have h := one_le_ksRounds k
  rw [f k, f 1, show ksRounds 1 = 1 by decide, randStep,
    show 3 * ksRounds k - 1 = 2 + (ksRounds k - 1) * 3 by omega]
  ring

end B2A

/-- Exact widths with fewer gates than the BCZ circuit. -/
theorem ksB2A_size_lt_bczB2A_iff (n k : ℕ) :
    (ksB2A n k).size < (bczB2A n k).size ↔
      B2A.WidthFits (ksB2AGates n 1) (B2A.gateStep n) (bczGates n) k := by
  rw [ksB2A_size, bczB2A_size, Nat.add_lt_add_iff_right, B2A.gates, B2A.widthFits_iff]

/-- Exact widths with fewer gates than the Coron circuit. -/
theorem ksB2A_size_lt_coronB2A_iff (n k : ℕ) :
    (ksB2A n k).size < (coronB2A n k).size ↔
      B2A.WidthFits (ksB2AGates n 1) (B2A.gateStep n) (coronGates n) k := by
  rw [ksB2A_size, coronB2A_size, Nat.add_lt_add_iff_right, B2A.gates, B2A.widthFits_iff]

/-- Exact widths with fewer random words than the BCZ circuit. -/
theorem ksB2A_randCount_lt_bczB2A_iff (n k : ℕ) :
    (ksB2A n k).randCount < (bczB2A n k).randCount ↔
      B2A.WidthFits (ksB2ARand n 1) (B2A.randStep n) (bczRand n) k := by
  rw [ksB2A_randCount, bczB2A_randCount, B2A.rands, B2A.widthFits_iff]

/-- Exact widths with fewer random words than the Coron circuit. -/
theorem ksB2A_randCount_lt_coronB2A_iff (n k : ℕ) :
    (ksB2A n k).randCount < (coronB2A n k).randCount ↔
      B2A.WidthFits (ksB2ARand n 1) (B2A.randStep n) (coronRand n) k := by
  rw [ksB2A_randCount, coronB2A_randCount, B2A.rands, B2A.widthFits_iff]

/-- At each fixed width both costs have a polynomial bound in the share count. -/
theorem ksB2A_isPolyBounded (k : ℕ) :
    IsPolyBounded (fun n => (ksB2A n k).size) ∧
    IsPolyBounded (fun n => (ksB2A n k).randCount) :=
  ⟨⟨3, (ksB2A_size_cubic k).1⟩, ⟨3, (ksB2A_randCount_cubic k).1⟩⟩

/-- At every fixed width both costs are little o of two to the power of the share count. -/
theorem ksB2A_cost_isLittleO (k : ℕ) :
    ((fun n => ((ksB2A n k).size : ℝ)) =o[atTop] fun n => (2 : ℝ) ^ n) ∧
    ((fun n => ((ksB2A n k).randCount : ℝ)) =o[atTop] fun n => (2 : ℝ) ^ n) := by
  have h : (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ)) =o[atTop] fun n => (2 : ℝ) ^ n := by
    simpa using isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3 (one_lt_two : (1 : ℝ) < 2)
  exact ⟨(ksB2A_size_cubic k).1.trans_isLittleO h, (ksB2A_randCount_cubic k).1.trans_isLittleO h⟩

private theorem eventually_lt {f g : ℕ → ℕ}
    (h : (fun n => (f n : ℝ)) =o[atTop] fun n => (2 : ℝ) ^ n)
    (hg : IsThetaAtTop g (fun n => 2 ^ n)) : ∀ᶠ n in atTop, f n < g n := by
  have he : (fun n : ℕ => (2 : ℝ) ^ n) =O[atTop] fun n => (g n : ℝ) := by
    simpa using hg.2
  obtain ⟨c, m, hm⟩ := (isBigOAtTop_iff _ _).mp hg.2
  have pos : ∀ᶠ n in atTop, 0 < ‖(g n : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hp := (Nat.pow_pos (by decide : 0 < 2) (n := n)).trans_le (hm n hn)
    have hpos := (Nat.pos_of_mul_pos_left hp)
    simpa using hpos
  simpa using (h.trans_isBigO he).eventuallyLT_norm_of_eventually_pos pos

/-- For every fixed width all four strict savings hold for all sufficiently large share counts. -/
theorem ksB2A_eventually_lt (k : ℕ) :
    ∀ᶠ n in atTop, (ksB2A n k).size < (bczB2A n k).size ∧
      (ksB2A n k).size < (coronB2A n k).size ∧
      (ksB2A n k).randCount < (bczB2A n k).randCount ∧
      (ksB2A n k).randCount < (coronB2A n k).randCount := by
  obtain ⟨hg, hr⟩ := ksB2A_cost_isLittleO k
  filter_upwards [eventually_lt hg bczGates_isTheta, eventually_lt hg coronGates_isTheta,
    eventually_lt hr bczRand_isTheta, eventually_ge_atTop 2] with n hb hc hm hn
  rw [bczB2A_size, coronB2A_size, bczB2A_randCount, coronB2A_randCount]
  exact ⟨hb.trans_le (Nat.le_succ _), hc.trans_le (Nat.le_succ _), hm,
    hm.trans_le (bczRand_le_coronRand n hn)⟩

end Masking.PINIConv
