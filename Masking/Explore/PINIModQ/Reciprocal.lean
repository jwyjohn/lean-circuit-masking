/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Threshold
public import Masking.Explore.PINIModQ.Conversion

/-!
# Exact rounding by a public reciprocal

Put `M = 2^k`, `D = 2^d`, `B = M / D` and `H = B / 2`.
For `d < k`, multiplying the sum by `ceil(M/q)`, adding `H` and
keeping the high `d` bits gives a quotient with an explicit error.
The error bound uses the sum of the representatives before reduction.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ

/-- Round a residue to the nearest of `2^d` points, with upward ties and wraparound. -/
def compressValue (q d x : ℕ) := ((2^d*x + q/2)/q)%2^d

/-- The one-bit specification agrees with the decoder. -/
theorem compressValue_one (q x : ℕ) : compressValue q 1 x = decodeBit q x := by
  simp [compressValue,decodeBit]

/-- Adding multiples of the modulus changes the quotient by multiples of `2^d`. -/
theorem compressValue_mod {q : ℕ} (hq : 0 < q) (d s : ℕ) :
    compressValue q d (s%q) = compressValue q d s := by
  have e : 2^d*s + q/2 = (2^d*(s%q)+q/2) + q*(2^d*(s/q)) := by
    conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div s q]
    ring
  unfold compressValue
  rw [e,Nat.add_mul_div_left _ _ hq,Nat.add_mul_mod_self_left]

namespace Compress

/-- Ceiling of the scaled reciprocal at a positive modulus. -/
def factor (k q : ℕ) := (2^k-1)/q+1

/-- Excess in the product of the public factor and the modulus. -/
def excess (k q : ℕ) := factor k q*q - 2^k

/-- Half of one unit in the output scale for `d < k`. -/
def half (k d : ℕ) := 2^(k-d-1)

/-- Natural value of the high bits of the biased word sum. -/
def readout (k q d s : ℕ) := ((s*factor k q+half k d)%2^k)/2^(k-d)

/-- Count of extra quotient steps caused by rounding up the reciprocal. -/
def extra (k q d s : ℕ) :=
  (2^(k-d)*((2^d*s+q/2)%q) + s*excess k q + half k d*(q%2))/(q*2^(k-d))

/-- Width that works for every sum of `n` canonical words. -/
def width (n q d : ℕ) := d+1 + Nat.clog 2 (n*(q-1)^2+1)

variable {n k q d : ℕ}

/-- Every canonical input gives a sum in the stated closed interval. -/
theorem sum_le (x : Words n k) (hx : ResidueShares q x) :
    (∑ j, (x j).toNat) ≤ n*(q-1) := by
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (x j).toNat)
    (q-1) (fun i _ => Nat.le_sub_one_of_lt (hx i))

/-- Every sum in this interval occurs when the modulus fits the word. -/
theorem realize (hq : 0 < q) (hk : q ≤ 2^k) {s : ℕ} (hs : s ≤ n*(q-1)) :
    ∃ x : Words n k, ResidueShares q x ∧ (∑ j, (x j).toNat) = s := by
  induction n generalizing s with
  | zero =>
    rw [zero_mul] at hs
    exact ⟨fun _ => 0, fun i => i.elim0, by simp [show s = 0 by omega]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨x,hx,e⟩ := ih (s := s - min s (q-1)) (by omega)
    have v := Nat.mod_eq_of_lt (show min s (q-1) < 2^k by omega)
    refine ⟨Fin.cons (BitVec.ofNat k (min s (q-1))) x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,BitVec.toNat_ofNat,v]; omega
      | succ j => exact hx j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,BitVec.toNat_ofNat,v,e]
      omega

/-- The upward error in the scaled reciprocal is less than one modulus. -/
theorem excess_spec (k : ℕ) (hq : 0 < q) :
    factor k q*q = 2^k + excess k q ∧ excess k q < q := by
  have p : 0 < 2^k := by positivity
  have v := Nat.div_add_mod (2^k-1) q
  have m := Nat.mod_lt (2^k-1) hq
  unfold excess factor
  rw [Nat.succ_mul, Nat.mul_comm ((2^k-1)/q)]
  omega

private theorem twice (hd : d < k) : 2^(k-d) = 2*half k d := by
  unfold half
  rw [← pow_succ', Nat.sub_add_cancel (by omega)]

/-- The readout differs by exactly the extra quotient steps modulo the output alphabet. -/
theorem readout_eq (hq : 0 < q) (hd : d < k) (s : ℕ) :
    readout k q d s = ((2^d*s+q/2)/q + extra k q d s)%2^d := by
  let a := 2^d*s+q/2
  let b := 2^(k-d)
  let u := b*(a%q)+s*excess k q+half k d*(q%2)
  have m : b*2^d = 2^k := by rw [← pow_add,Nat.sub_add_cancel hd.le]
  have e : q*(s*factor k q+half k d) = u + q*b*(a/q) := by
    calc
      _ = s*(factor k q*q) + half k d*q := by ring
      _ = s*(b*2^d + excess k q) + half k d*(q%2+2*(q/2)) := by
        rw [(excess_spec k hq).1,m,Nat.mod_add_div]
      _ = b*a + s*excess k q + half k d*(q%2) := by
        unfold a b
        rw [twice hd]
        ring
      _ = _ := by
        unfold u
        conv => lhs; arg 1; arg 1; arg 2; rw [← Nat.mod_add_div a q]
        ring
  unfold readout
  rw [← show 2^(k-d)*2^d = 2^k from m, Nat.mod_mul_right_div_self,
    ← Nat.mul_div_mul_left _ _ hq, e, Nat.add_mul_div_left _ _ (Nat.mul_pos hq (by positivity)),
    Nat.add_comm (u / _)]
  rfl

/-- Exact pointwise condition including a possible wrap by the entire alphabet. -/
theorem readout_iff (hq : 0 < q) (hd : d < k) (s : ℕ) :
    readout k q d s = compressValue q d (s%q) ↔ extra k q d s % 2^d = 0 := by
  rw [readout_eq hq hd,compressValue_mod hq]
  unfold compressValue
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((2^d*s+q/2)/q))
      (show _ + extra k q d s ≡ _ + 0 [MOD 2^d] from h)
  · intro h
    rw [← Nat.add_mod_mod, h, add_zero]

/-- A half unit of error budget covers both even and odd moduli. -/
theorem accurate (hq : 0 < q) (hd : d < k) (s : ℕ) (hs : s*excess k q < half k d) :
    readout k q d s = compressValue q d (s%q) := by
  apply (readout_iff hq hd s).mpr
  have h := Nat.mul_le_mul_left (2^(k-d)) (Nat.mod_lt (2^d*s+q/2) hq)
  rw [Nat.mul_succ, Nat.mul_comm _ q] at h
  have r := Nat.mul_le_mul_left (half k d) (show q%2 ≤ 1 by omega)
  rw [mul_one] at r
  have := twice hd
  unfold extra
  rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]

/-- The stated width gives a strict bound for all canonical input sums. -/
theorem precision (hq : 0 < q) (hk : width n q d ≤ k) :
    d < k ∧ n*(q-1)*excess k q < half k d := by
  unfold width at hk
  have e := (excess_spec k hq).2
  have b := Nat.mul_le_mul_left (n*(q-1)) (show excess k q ≤ q-1 by omega)
  rw [Nat.mul_assoc n (q-1) (q-1),← pow_two] at b
  have c : n*(q-1)^2+1 ≤ 2^(k-d-1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  unfold half
  omega

end Compress
end Masking.PINIModQ
