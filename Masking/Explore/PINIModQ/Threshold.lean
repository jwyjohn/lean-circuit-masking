/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Arithmetic

/-!
# Public thresholds and rounding a residue to one bit

The two thresholds are nested. Their XOR selects the interval.
Adding a public bias puts each comparison in the high bit.
-/

@[expose] public section

namespace Masking.PINIModQ

/-- Round twice the residue divided by the modulus to the nearest integer.
Take ties upwards and keep the low bit. -/
def decodeBit (q x : ℕ) : ℕ := ((2*x + q/2) / q) % 2

/-- The first integer at or above one quarter of the modulus. -/
def lo (q : ℕ) : ℕ := (q + 3) / 4

/-- The first integer at or above three quarters of the modulus. -/
def hi (q : ℕ) : ℕ := (3*q + 3) / 4

/-- Bias for comparison with a threshold up to half the alphabet size. -/
def bias (k c : ℕ) : BitVec k := BitVec.ofNat k (2^(k-1) - c)

/-- Extract the high bit in position zero. -/
def high {k : ℕ} (x : BitVec k) : BitVec k := x >>> (k-1)

/-- Two biased additions, one XOR and a shift. -/
def intervalWord {k : ℕ} (q : ℕ) (x : BitVec k) : BitVec k :=
  high ((x + bias k (lo q)) ^^^ (x + bias k (hi q)))

variable {q k c x : ℕ}

/-- Rounding has two transitions on the canonical representatives. -/
theorem decodeBit_eq (hx : x < q) :
    decodeBit q x = if lo q ≤ x ∧ x < hi q then 1 else 0 := by
  unfold decodeBit lo hi
  by_cases h : 2*x + q/2 < q
  · rw [Nat.div_eq_of_lt h, ite_eq_right (by omega)]
  by_cases h' : 2*x + q/2 < 2*q
  · have e : (2*x + q/2) / q = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e, ite_eq_left (by omega)]
  have e : (2*x + q/2) / q = 2 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [e, ite_eq_right (by omega)]

/-- The lower endpoint is included and the upper endpoint is excluded. -/
theorem decodeBit_eq_one_iff (hx : x < q) :
    decodeBit q x = 1 ↔ lo q ≤ x ∧ x < hi q := by
  rw [decodeBit_eq hx]
  split <;> simp_all

/-- Rotating the interval to the end of the residue range gives one threshold. -/
theorem decodeBit_rotate (hx : x < q) :
    decodeBit q x = if lo q + (q-hi q) ≤ (x + (q-hi q)) % q then 1 else 0 := by
  rw [decodeBit_eq hx]
  unfold lo hi
  by_cases h : x + (q-(3*q+3)/4) < q
  · rw [Nat.mod_eq_of_lt h]
    split <;> split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : q ≤ x + (q-(3*q+3)/4)), Nat.mod_eq_of_lt (by omega)]
  split <;> split <;> omega

private theorem halves (hk : 0 < k) : 2^k = 2*2^(k-1) := by
  cases k with
  | zero => omega
  | succ k => simp [pow_succ, Nat.mul_comm]

/-- For a positive width and a threshold up to half the alphabet size,
this is the exact input domain of the high bit comparison. -/
theorem high_bias_iff (hk : 0 < k) (hc : c ≤ 2^(k-1)) (a : BitVec k) :
    (high (a + bias k c)).toNat = (if c ≤ a.toNat then 1 else 0) ↔
      a.toNat < 2^(k-1) + c := by
  have := halves hk
  have ha := a.isLt
  have hb : (bias k c).toNat = 2^(k-1) - c := by
    rw [bias, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [high, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hb]
  by_cases h : a.toNat < 2^(k-1) + c
  · rw [Nat.mod_eq_of_lt (by omega), iff_true_intro h, iff_true]
    split
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ a.toNat + (2^(k-1)-c)),
    Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), ite_eq_left (by omega)]
  omega

/-- XOR cancels the two high bits above the upper threshold. -/
theorem intervalWord_toNat (hk : 2*q ≤ 2^k) (a : BitVec k) (ha : a.toNat < q) :
    (intervalWord q a).toNat = decodeBit q a.toNat := by
  have h : 0 < k := by
    cases k with
    | zero => norm_num at hk; omega
    | succ => omega
  have := halves h
  have l := (high_bias_iff (c := lo q) h (by unfold lo; omega) a).mpr (by omega)
  have u := (high_bias_iff (c := hi q) h (by unfold hi; omega) a).mpr (by omega)
  have lin : IsXorLinear (high (k := k)) := isXorLinear_ushiftRight _
  rw [intervalWord, lin, BitVec.toNat_xor, l, u, decodeBit_eq ha]
  have hle : lo q ≤ hi q := by unfold lo hi; omega
  split <;> split <;> split <;> first | omega | rfl

end Masking.PINIModQ
