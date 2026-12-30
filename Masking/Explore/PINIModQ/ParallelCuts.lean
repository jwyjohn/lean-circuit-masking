/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredAdd

/-!
# Parallel subtraction of public multiples

Write vᵢ for the word sum minus i times q. Threshold i contributes
the XOR of two successive words when the sum reaches i times q.
The selected differences cancel up to the last active threshold.
-/

@[expose] public section

namespace Masking.PINIModQ.Cuts

variable {k q : ℕ}

/-- Candidate after subtracting the first `i` copies of the modulus. -/
def candidate (q : ℕ) (x : BitVec k) (i : ℕ) := x - BitVec.ofNat k (i*q)

/-- The correction at threshold `(i+1)*q` reads only the original sum. -/
def changeAt (q : ℕ) (x : BitVec k) (i : ℕ) :=
  let a := candidate q x i
  let b := candidate q x (i+1)
  a ^^^ (if b.msb then a else b)

/-- The original sum and all selected corrections through threshold `m`. -/
def reduce (q : ℕ) (x : BitVec k) : ℕ → BitVec k
  | 0 => x
  | m+1 => reduce q x m ^^^ changeAt q x m

private theorem sign {i : ℕ} (hi : 0 < i) (hk : 2*(i*q) ≤ 2^k)
    (x : BitVec k) (hx : 2*x.toNat < 2^k + 2*q) :
    (candidate q x i).msb = true ↔ x.toNat < i*q := by
  have v : (BitVec.ofNat k (i*q)).toNat = i*q := by
    have : 0 < 2^k := by positivity
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have := Nat.le_mul_of_pos_left q hi
  unfold candidate
  by_cases h : x.toNat < i*q
  · have e := BitVec.toNat_sub_of_lt (show x < BitVec.ofNat k (i*q) by
      rw [BitVec.lt_def,v]; exact h)
    exact iff_of_true (BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)) h
  have e := BitVec.toNat_sub_of_le (show BitVec.ofNat k (i*q) ≤ x by
    rw [BitVec.le_def,v]; omega)
  rw [BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)]
  simp [h]

/-- A prefix of the parallel tests subtracts the smaller of the quotient
and the number of tests. -/
theorem reduce_eq (hq : 0 < q) (x : BitVec k) (hx : 2*x.toNat < 2^k+2*q)
    (m : ℕ) (hk : 2*(m*q) ≤ 2^k) :
    reduce q x m = candidate q x (min m (x.toNat/q)) := by
  induction m with
  | zero => simp [reduce,candidate]
  | succ m ih =>
    have hm := Nat.mul_le_mul_right q (Nat.le_succ m)
    rw [reduce,ih ((Nat.mul_le_mul_left 2 hm).trans hk),changeAt]
    dsimp only
    simp only [sign (Nat.succ_pos _) hk x hx,← Nat.div_lt_iff_lt_mul hq]
    split
    · rename_i h
      rw [min_eq_right (by omega : x.toNat/q ≤ m),min_eq_right h.le]
      simp
    · rename_i h
      rw [min_eq_left (by omega : m ≤ x.toNat/q),min_eq_left (by omega : m+1 ≤ x.toNat/q)]
      simp [← BitVec.xor_assoc]

/-- Correct reduction from `m+1` canonical inputs with one sign bit
for the largest subtracted multiple. -/
theorem reduce_toNat (hq : 0 < q) (x : BitVec k) (m : ℕ)
    (hx : x.toNat < (m+1)*q) (hk : 2*(m*q) ≤ 2^k) :
    (reduce q x m).toNat = x.toNat % q := by
  have hd := (Nat.div_lt_iff_lt_mul hq).mpr hx
  rw [Nat.succ_mul] at hx
  have e := Nat.div_add_mod x.toNat q
  rw [Nat.mul_comm q] at e
  have v : (BitVec.ofNat k (x.toNat/q*q)).toNat = x.toNat/q*q := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [reduce_eq hq x (by omega) m hk,min_eq_right (by omega),candidate,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def,v]; omega),v]
  omega

/-- Two thresholds can already exceed the range of the sign test. -/
theorem narrow : (reduce 3 (0 : BitVec 3) 2).toNat = 7 := by decide

end Masking.PINIModQ.Cuts
