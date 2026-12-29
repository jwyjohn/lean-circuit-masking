/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Program

/-!
# The sign test for one conditional subtraction

For `0 < q` and `2 * q ≤ 2 ^ k`, the sum of two canonical residues
fits in a word. Subtracting `q` from a value below `2 * q` gives an
integer between `-q` and `q - 1`, within the signed range.
-/

@[expose] public section

namespace Masking.PINIModQ

open CGV

variable {k q : ℕ}

/-- A word with each bit equal to the high bit of `d`. -/
def signMask (d : BitVec k) : BitVec k := -(d >>> (k - 1))

/-- The shift leaves one bit. Negation spreads it to all positions. -/
theorem signMask_eq (d : BitVec k) :
    signMask d = if d.msb then BitVec.allOnes k else 0 := by
  by_cases hk : k = 0
  · subst k
    exact Subsingleton.elim _ _
  have e : d >>> (k - 1) = bitWord k d.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    simpa using shift_bit d (k - 1) (by omega)
  unfold signMask
  rw [e]
  cases d.msb <;> simp [bitWord, BitVec.neg_one_eq_allOnes]

/-- The combined shift and negation commute with XOR. -/
theorem signMask_linear : IsXorLinear (signMask (k := k)) := by
  intro a b
  simp only [signMask_eq, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> simp

/-- The mask selects the original word exactly when the sign bit is set. -/
theorem select_eq (s d : BitVec k) :
    d ^^^ (signMask d &&& (s ^^^ d)) = if d.msb then s else d := by
  rw [signMask_eq]
  split
  · rw [BitVec.allOnes_and, BitVec.xor_comm s d, ← BitVec.xor_assoc]
    simp
  · simp

/-- Keep the original word when the high bit of the difference is set.
This tests underflow for `0 < q`, `2 * q ≤ 2 ^ k` and `s.toNat < 2 * q`. -/
def conditionalSub (q : ℕ) (s : BitVec k) : BitVec k :=
  let d := s - BitVec.ofNat k q
  if d.msb then s else d

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, one subtraction reduces every input below `2 * q`. -/
theorem conditionalSub_toNat (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (s : BitVec k) (hs : s.toNat < 2 * q) :
    (conditionalSub q s).toNat = s.toNat % q := by
  have v : (BitVec.ofNat k q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.lt_add_of_pos_right hq).trans_le
      (show q + q ≤ 2 ^ k by rwa [two_mul] at hk))]
  unfold conditionalSub
  dsimp only
  by_cases h : s.toNat < q
  · have e := BitVec.toNat_sub_of_lt (show s < BitVec.ofNat k q by
      rw [BitVec.lt_def, v]; exact h)
    have sign : (s - BitVec.ofNat k q).msb = true :=
      BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)
    rw [ite_eq_left sign, Nat.mod_eq_of_lt h]
  · have e := BitVec.toNat_sub_of_le (show BitVec.ofNat k q ≤ s by
      rw [BitVec.le_def, v]; omega)
    have sign : (s - BitVec.ofNat k q).msb = false :=
      BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [sign, ite_eq_right (by decide), e, v, Nat.mod_eq_sub_mod (by omega : q ≤ s.toNat),
      Nat.mod_eq_of_lt (by omega)]

/-- At `0 < q` and `2 * q ≤ 2 ^ k`, reduce the sum of two inputs below `q`. -/
theorem conditionalSub_add (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (a b : BitVec k) (ha : a.toNat < q) (hb : b.toNat < q) :
    (conditionalSub q (a + b)).toNat = (a.toNat + b.toNat) % q := by
  have h := BitVec.toNat_add_of_lt (x := a) (y := b) (by omega)
  rw [conditionalSub_toNat hq hk _ (by omega), h]

end Masking.PINIModQ
