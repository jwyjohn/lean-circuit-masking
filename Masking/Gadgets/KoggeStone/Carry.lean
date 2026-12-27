/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Borrow
public import Mathlib.Data.Nat.Log

/-!
# The Kogge-Stone carry recursion

The carry chain of an addition has a linear depth when it goes from bit to bit.
The recursion of Kogge and Stone doubles the length of the carry window in each step.
Thus a logarithmic number of steps gives all carries.

The recursion has two words. For the inputs `x` and `y`:

* the propagate word starts with `p = x ⊕ y`, and a step gives `p ∧ (p ≪ 2 ^ i)`;
* the generate word starts with `g = x ∧ y`, and a step gives `g ⊕ (p ∧ (g ≪ 2 ^ i))`.

## Main definitions

* `Masking.ksP`, `Masking.ksG`: the propagate word and the generate word after `i` steps.
* `Masking.ksRounds k`: the number of steps for `k`-bit words, `max ⌈log2 (k - 1)⌉ 1`.

## Main statements

* `Masking.carry_eq_ksG_xor`: the carry into position `m + 1` from the words after `i` steps.
* `Masking.add_eq_xor_ksG`: the addition modulo `2 ^ k` with the Kogge-Stone recursion.

## References

* P. M. Kogge, H. S. Stone, *A Parallel Algorithm for the Efficient Solution of a General Class of
  Recurrence Equations*, IEEE Transactions on Computers 1973.
* B. Jungk, R. Petri, M. Stöttinger, *Efficient Side-Channel Protections of ARX Ciphers*,
  TCHES 2018, Algorithm 1. The recursion and the number of steps are from this source.
-/

@[expose] public section

namespace Masking

variable {k : ℕ}

/-- The propagate word of the Kogge-Stone recursion after `i` steps. -/
def ksP (x y : BitVec k) : ℕ → BitVec k
  | 0 => x ^^^ y
  | i + 1 => ksP x y i &&& (ksP x y i <<< 2 ^ i)

/-- The generate word of the Kogge-Stone recursion after `i` steps. -/
def ksG (x y : BitVec k) : ℕ → BitVec k
  | 0 => x &&& y
  | i + 1 => ksG x y i ^^^ (ksP x y i &&& (ksG x y i <<< 2 ^ i))

/-- The number of steps of the Kogge-Stone recursion for `k`-bit words. -/
def ksRounds (k : ℕ) : ℕ := max (Nat.clog 2 (k - 1)) 1

/-- The recursion has at least one step. -/
theorem one_le_ksRounds (k : ℕ) : 1 ≤ ksRounds k := le_max_right _ _

/-- The carry window of the last step covers all positions that the sum uses. -/
theorem le_two_pow_ksRounds (k : ℕ) : k ≤ 2 ^ ksRounds k + 1 := by
  have h : k - 1 ≤ 2 ^ Nat.clog 2 (k - 1) := Nat.le_pow_clog (by decide) _
  have h' : 2 ^ Nat.clog 2 (k - 1) ≤ 2 ^ ksRounds k :=
    Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  omega

/-- The carry into position `m + 1`: the generate bit of the window of length `2 ^ i`, and the
carry into the window if all positions of the window propagate.
The subtraction of natural numbers gives zero when the window contains position zero. The carry
into position zero is `false`. -/
theorem carry_eq_ksG_xor (x y : BitVec k) (i m : ℕ) (hm : m < k) :
    BitVec.carry (m + 1) x y false =
      ((ksG x y i).getLsbD m ^^
        ((ksP x y i).getLsbD m && BitVec.carry (m + 1 - 2 ^ i) x y false)) := by
  induction i generalizing m with
  | zero =>
    rw [carry_succ_eq_majority]
    simp only [ksG, ksP, BitVec.getLsbD_and, BitVec.getLsbD_xor, pow_zero, Nat.add_sub_cancel]
    cases x.getLsbD m <;> cases y.getLsbD m <;> cases BitVec.carry m x y false <;> rfl
  | succ i ih =>
    have hp : 0 < 2 ^ i := Nat.two_pow_pos i
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; omega
    rw [ih m hm]
    simp only [ksG, ksP, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hm,
      decide_true, Bool.true_and]
    by_cases h : m < 2 ^ i
    · simp [h, show m + 1 - 2 ^ i = 0 by omega, show m + 1 - 2 ^ (i + 1) = 0 by omega]
    · have e := ih (m - 2 ^ i) (by omega)
      rw [show m - 2 ^ i + 1 = m + 1 - 2 ^ i by omega,
        show m + 1 - 2 ^ i - 2 ^ i = m + 1 - 2 ^ (i + 1) by omega] at e
      rw [e]
      simp only [h, decide_false, Bool.not_false, Bool.true_and]
      cases (ksG x y i).getLsbD m <;> cases (ksP x y i).getLsbD m <;>
        cases (ksG x y i).getLsbD (m - 2 ^ i) <;> cases (ksP x y i).getLsbD (m - 2 ^ i) <;>
        cases BitVec.carry (m + 1 - 2 ^ (i + 1)) x y false <;> rfl

/-- The addition modulo `2 ^ k` with the Kogge-Stone recursion: `i` steps are sufficient when
`k ≤ 2 ^ i + 1`. -/
theorem add_eq_xor_ksG (x y : BitVec k) (i : ℕ) (hi : k ≤ 2 ^ i + 1) :
    x + y = x ^^^ y ^^^ (ksG x y i <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  rw [getLsbD_add_eq_carry _ _ m hm, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft]
  cases m with
  | zero => simp
  | succ m =>
    rw [carry_eq_ksG_xor x y i m (by omega), show m + 1 - 2 ^ i = 0 by omega]
    simp [hm]

/-- The number of steps has the order of the binary logarithm: the upper bound. -/
theorem ksRounds_le (k : ℕ) (hk : 2 ≤ k) : ksRounds k ≤ 2 * Nat.log 2 k := by
  have hl : 1 ≤ Nat.log 2 k := Nat.log_pos (by decide) hk
  have hc : Nat.clog 2 (k - 1) ≤ Nat.log 2 k + 1 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) k
    omega
  unfold ksRounds
  omega

/-- The number of steps has the order of the binary logarithm: the lower bound. -/
theorem log_le_ksRounds (k : ℕ) : Nat.log 2 k ≤ 2 * ksRounds k := by
  have h := le_two_pow_ksRounds k
  have h1 := one_le_ksRounds k
  have hp : 2 ^ ksRounds k + 1 < 2 ^ (ksRounds k + 1) := by
    have : 2 ^ 1 ≤ 2 ^ ksRounds k := Nat.pow_le_pow_right (by decide) h1
    rw [pow_succ]
    omega
  have := Nat.log_lt_of_lt_pow' (b := 2) (x := ksRounds k + 1) (by omega) (h.trans_lt hp)
  omega

end Masking
