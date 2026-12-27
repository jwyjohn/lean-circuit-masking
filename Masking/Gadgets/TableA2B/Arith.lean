/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Circuit
public import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic of chunks

The table-based conversions divide a word into chunks with `c` bits.
This file gives the arithmetic of chunks that the proofs use.

## Main definitions

* `Masking.Chunk.low t v`: the last `t` bits of the word `v`.
* `Masking.Chunk.rep c v m`: the sum `v + (v ≪ c) + … + (v ≪ (m - 1) * c)`.

## Main statements

* `Masking.Chunk.split`: a word is the sum of its last bits and of its first bits.
* `Masking.Chunk.sum_eq`, `Masking.Chunk.next_eq`: the effect of one step of the
  one-table version of the method of Coron and Tchulkine (`Masking.ctA2B`).
* `Masking.Chunk.injective_sub_mul`, `Masking.Chunk.injective_entry`: the masks are bijective.
-/

@[expose] public section

namespace Masking.Chunk

variable {K : ℕ}

/-- The last `t` bits of a word. -/
abbrev low (t : ℕ) (v : BitVec K) : BitVec K := v &&& lowMask K t

/-! ### Bits -/

/-- The bits of `low t v`. -/
theorem getLsbD_low (t : ℕ) (v : BitVec K) (i : ℕ) :
    (low t v).getLsbD i = (decide (i < t) && v.getLsbD i) := by
  by_cases hi : i < K
  · rw [BitVec.getLsbD_and, lowMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, Bool.true_and, Bool.and_comm]
  · simp [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt hi)]

/-- The number of `low t v` is the number of `v` modulo `2 ^ t`. -/
theorem toNat_low (t : ℕ) (v : BitVec K) : (low t v).toNat = v.toNat % 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, getLsbD_low, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]

/-- The last bits of an XOR. -/
theorem low_xor (t : ℕ) (u v : BitVec K) : low t (u ^^^ v) = low t u ^^^ low t v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_low, BitVec.getLsbD_xor]
  cases decide (i < t) <;> simp

/-- The last `s` bits of the last `t` bits, for `s ≤ t`. -/
theorem low_low {s t : ℕ} (h : s ≤ t) (v : BitVec K) : low s (low t v) = low s v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_low]
  by_cases hi : i < s
  · simp [hi, hi.trans_le h]
  · simp [hi]

/-- The last `t` bits of the last `s` bits, for `s ≤ t`. -/
theorem low_low' {s t : ℕ} (h : s ≤ t) (v : BitVec K) : low t (low s v) = low s v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_low]
  by_cases hi : i < s
  · simp [hi, hi.trans_le h]
  · simp [hi]

/-- All bits of a word are the word. -/
theorem low_width (v : BitVec K) : low K v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_low, decide_eq_true hi, Bool.true_and]

/-- The word `p` has at most `t` bits. Then the sum of `p` and of a shifted word is their XOR. -/
theorem add_shl_eq_xor {t : ℕ} {p : BitVec K} (hp : low t p = p) (y : BitVec K) :
    p + y <<< t = p ^^^ y <<< t := by
  have hb (i : ℕ) (hi : i < K) : (p.getLsbD i && (y <<< t).getLsbD i) = false := by
    rw [← hp, getLsbD_low, BitVec.getLsbD_shiftLeft]
    by_cases h : i < t <;> simp [h]
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := hb i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    revert this
    cases p.getLsbD i <;> cases (y <<< t).getLsbD i <;> simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hb i hi]
    simp

/-- A word is the sum of its last `t` bits and of its other bits. -/
theorem split (t : ℕ) (v : BitVec K) : low t v + (v >>> t) <<< t = v := by
  rw [add_shl_eq_xor (low_low le_rfl v)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_low, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < t
  · simp [h]
  · simp [h, hi, Nat.add_sub_of_le (Nat.le_of_not_lt h)]

/-- The first bits of a word that is a sum of two parts. -/
theorem join_shr {t m : ℕ} (hm : m ≤ K) {p : BitVec K} (hp : low t p = p) (y : BitVec K) :
    (low m (p ^^^ y <<< t)) >>> t = low (m - t) y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight, getLsbD_low, getLsbD_low, BitVec.getLsbD_xor, ← hp, getLsbD_low,
    BitVec.getLsbD_shiftLeft]
  by_cases h : t + i < m
  · simp [h, show i < m - t by omega, show t + i < K by omega]
  · simp [h, show ¬ i < m - t by omega]

/-- The last bits of a word that is a sum of two parts. -/
theorem join_low {t m : ℕ} (h : t ≤ m) {p : BitVec K} (hp : low t p = p) (y : BitVec K) :
    low t (low m (p ^^^ y <<< t)) = p := by
  rw [low_low h, low_xor, hp]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_xor, getLsbD_low, BitVec.getLsbD_shiftLeft]
  by_cases hi : i < t <;> simp [hi]

/-! ### Reduction modulo a power of two -/

/-- A shifted word has no effect on the last bits of a sum. -/
theorem low_add_shl (t : ℕ) (u y : BitVec K) : low t (u + y <<< t) = low t u := by
  by_cases h : t ≤ K
  · have hd : 2 ^ t ∣ 2 ^ K := Nat.pow_dvd_pow 2 h
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, toNat_low, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod_left,
      Nat.add_zero, Nat.mod_mod]
  · rw [BitVec.shiftLeft_eq_zero (Nat.le_of_not_le h)]
    simp

/-- Reduce the first summand before the addition. -/
theorem low_add_left (t : ℕ) (u v : BitVec K) : low t (low t u + v) = low t (u + v) := by
  rw [← low_add_shl t (low t u + v) (u >>> t)]
  congr 1
  have h := split t u
  linear_combination h

/-- Reduce a word before the negation. -/
theorem low_neg (t : ℕ) (v : BitVec K) : low t (-low t v) = low t (-v) := by
  rw [← low_add_shl t (-v) (v >>> t)]
  congr 1
  have h := split t v
  linear_combination (-1 : BitVec K) * h

/-- Bits that a reduction removes have no effect. -/
theorem low_shl_congr {c s m : ℕ} (h : m ≤ s + c) {u v : BitVec K} (huv : low s u = low s v) :
    low m (u <<< c) = low m (v <<< c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (fun z => z.getLsbD (i - c)) huv
  simp only [getLsbD_low] at this
  rw [getLsbD_low, getLsbD_low, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < m
  · by_cases h2 : i < c
    · simp [h2]
    · rw [decide_eq_true (show i - c < s by omega), Bool.true_and, Bool.true_and] at this
      rw [this]
  · simp [h1]

/-! ### The repeated word -/

/-- The word after `m` steps of the loop `acc ← (acc ≪ c) + v` from the start value zero. -/
def rep (c : ℕ) (v : BitVec K) (m : ℕ) : BitVec K := (fun a : BitVec K => a <<< c + v)^[m] 0

/-- The last step of the loop. -/
theorem rep_succ (c : ℕ) (v : BitVec K) (m : ℕ) : rep c v (m + 1) = rep c v m <<< c + v :=
  Function.iterate_succ_apply' _ _ _

/-- The repeated word is a product with the repeated one. -/
theorem rep_eq_mul (c : ℕ) (v : BitVec K) (m : ℕ) : rep c v m = v * rep c 1 m := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    rw [rep_succ, rep_succ, ih, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
    ring

/-- One more chunk at the first position. -/
theorem rep_succ' (c : ℕ) (v : BitVec K) (m : ℕ) :
    rep c v (m + 1) = rep c v m + v <<< (c * m) := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    have h := (rep_succ c v m).symm.trans ih
    rw [rep_succ, ih, Nat.mul_succ, BitVec.shiftLeft_add]
    simp only [BitVec.shiftLeft_eq_mul_twoPow] at h ⊢
    linear_combination h

/-- The repeated one of a word with `n` chunks: a shift by one chunk removes the last one. -/
theorem rep_one_eq (c n : ℕ) :
    (rep c 1 n : BitVec (c * n)) = 1 + (rep c 1 n : BitVec (c * n)) <<< c := by
  have h := (rep_succ c (1 : BitVec (c * n)) n).symm.trans (rep_succ' c 1 n)
  have h0 : (1 : BitVec (c * n)) <<< (c * n) = 0 := BitVec.shiftLeft_eq_zero le_rfl
  rw [h0] at h
  linear_combination (-1 : BitVec (c * n)) * h

/-- The two masks of the conversion together: `(r ‖ … ‖ r) + Γ = w * rep c 1 n`. -/
theorem rep_add_rep (c n : ℕ) (w : BitVec (c * n)) :
    rep c (low c w) n + rep c (w ^^^ low c w) (n - 1) = w * rep c 1 n := by
  cases n with
  | zero => exact Subsingleton.elim (α := BitVec 0) _ _
  | succ m =>
    have hg : w ^^^ low c w = (w >>> c) <<< c := by
      have h := (add_shl_eq_xor (low_low le_rfl w) (w >>> c)).symm.trans (split c w)
      calc w ^^^ low c w = (low c w ^^^ (w >>> c) <<< c) ^^^ low c w := by rw [h]
        _ = _ := by rw [BitVec.xor_comm (low c w), BitVec.xor_assoc]; simp
    have h0 : (w ^^^ low c w) <<< (c * m) = 0 := by
      rw [hg, ← BitVec.shiftLeft_add]
      exact BitVec.shiftLeft_eq_zero (by rw [Nat.mul_succ]; omega)
    have h1 : rep c (w ^^^ low c w) (m + 1 - 1) = rep c (w ^^^ low c w) (m + 1) := by
      rw [rep_succ', h0, Nat.add_sub_cancel]
      simp
    rw [h1, rep_eq_mul c (low c w), rep_eq_mul c (w ^^^ low c w), hg]
    have h := split c w
    linear_combination rep c 1 (m + 1) * h

/-- The bits of the repeated word. -/
theorem getLsbD_rep (c : ℕ) {v : BitVec K} (hv : low c v = v) (m i : ℕ) (hi : i < K) :
    (rep c v m).getLsbD i = (decide (i < c * m) && v.getLsbD (i % c)) := by
  induction m generalizing i with
  | zero => simp [rep]
  | succ m ih =>
    rw [rep_succ, BitVec.add_comm, add_shl_eq_xor hv, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, Nat.mul_succ]
    by_cases h : i < c
    · simp [h, Nat.mod_eq_of_lt h, show i < c * m + c by omega]
    · have e : v.getLsbD i = false := by rw [← hv, getLsbD_low]; simp [h]
      rw [ih (i - c) (by omega), e, ← Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
      by_cases h' : i < c * m + c
      · simp [h, hi, h', show i - c < c * m by omega]
      · simp [h', show ¬ i - c < c * m by omega]

/-- Each chunk of the word `r ‖ … ‖ r` is `r`. -/
theorem low_rep_shr (c n i : ℕ) (hi : i < n) {v : BitVec (c * n)} (hv : low c v = v) :
    low c (rep c v n >>> (c * i)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [getLsbD_low, BitVec.getLsbD_ushiftRight]
  by_cases h : j < c
  · have : c * i + j < c * n := by
      have := Nat.mul_le_mul_left c hi
      rw [Nat.mul_succ] at this
      omega
    rw [getLsbD_rep c hv n _ this]
    simp [h, this, Nat.mod_eq_of_lt h]
  · rw [← hv, getLsbD_low]
    simp [h]

/-! ### One step of the conversion -/

variable {c m : ℕ} {S : BitVec K}

/-- The sum of the word `A` and of the last chunk of the mask. -/
theorem sum_eq (m c : ℕ) (X β W : BitVec K) :
    low m (low m (X - β - W) + low c β) = low m (X - (β >>> c) <<< c - W) := by
  rw [low_add_left]
  congr 1
  have h := split c β
  linear_combination h

/-- The last chunk of this sum is `X - w`. -/
theorem addr_eq (hS : S = 1 + S <<< c) (h : c ≤ m) (X y w : BitVec K) :
    low c (low m (X - y <<< c - w * S)) = low c (X - w) := by
  rw [low_low h, ← low_add_shl c (X - w) (-y - w * S)]
  congr 1
  rw [BitVec.shiftLeft_eq_mul_twoPow] at hS ⊢
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  linear_combination (-w) * hS

/-- The addition of the table entry: the result is `a + w` with the Boolean mask in the last
chunk. -/
theorem add_entry_eq (c : ℕ) (a w : BitVec K) :
    (a ^^^ low c a) + ((low c a + w) ^^^ low c w) = (a + w) ^^^ low c w := by
  have h (v : BitVec K) : v = low c v ^^^ (v >>> c) <<< c :=
    (split c v).symm.trans (add_shl_eq_xor (low_low le_rfl v) _)
  have ha : a ^^^ low c a = (a >>> c) <<< c := by
    conv_lhs => rw [h a]
    rw [low_xor, low_low le_rfl]
    have : low c ((a >>> c) <<< c) = 0 := by
      have := low_add_shl c 0 (a >>> c)
      simpa using this
    rw [this, BitVec.xor_comm (low c a), BitVec.xor_assoc]
    simp
  have key (p u y z : BitVec K) (hp : low c p = p) (hz : low c z = z) (hu : u = p + y <<< c) :
      u ^^^ z = (p ^^^ z) + y <<< c := by
    have hpz : low c (p ^^^ z) = p ^^^ z := by rw [low_xor, hp, hz]
    rw [add_shl_eq_xor hpz, hu, add_shl_eq_xor hp, BitVec.xor_assoc, BitVec.xor_assoc,
      BitVec.xor_comm z]
  let v := low c a + w
  have h1 := key (low c v) v (v >>> c) (low c w) (low_low le_rfl v) (low_low le_rfl w)
    (split c v).symm
  have h2 := key (low c v) (a + w) (a >>> c + v >>> c) (low c w) (low_low le_rfl v)
    (low_low le_rfl w) (by
      have e1 := split c v
      have e2 := split c a
      rw [BitVec.shiftLeft_eq_mul_twoPow] at e1 e2 ⊢
      linear_combination (-1 : BitVec K) * e2 - e1)
  rw [ha, h1, h2]
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  ring

/-- The word after the addition of the table entry: the last chunk is `X ⊕ w`, and the other
chunks are the next word `A`. -/
theorem next_eq (hS : S = 1 + S <<< c) (m : ℕ) (X y w : BitVec K) :
    low m ((low m (X - y <<< c - w * S) + w) ^^^ low c w) =
      low m ((low c X ^^^ low c w) ^^^ (X >>> c - y - w * S) <<< c) := by
  have e : X - y <<< c - w * S + w = low c X ^^^ (X >>> c - y - w * S) <<< c := by
    rw [← add_shl_eq_xor (low_low le_rfl X)]
    have hX := split c X
    simp only [BitVec.shiftLeft_eq_mul_twoPow] at hS hX ⊢
    linear_combination (-1 : BitVec K) * hX - w * hS
  rw [low_xor, low_add_left, e, ← low_xor, BitVec.xor_assoc, BitVec.xor_assoc,
    BitVec.xor_comm (low c w)]

/-- The chunks of the result. -/
theorem collect_eq (D : BitVec K) :
    low (c * m) D ^^^ low c (D >>> (c * m)) <<< (c * m) = low (c * (m + 1)) D := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_low, getLsbD_low, BitVec.getLsbD_shiftLeft, getLsbD_low,
    BitVec.getLsbD_ushiftRight, Nat.mul_succ]
  by_cases h : i < c * m
  · simp [h, show i < c * m + c by omega]
  · rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)]
    by_cases h' : i < c * m + c
    · simp [h, h', hi, show i - c * m < c by omega]
    · simp [h, h', show ¬ i - c * m < c by omega]

/-! ### The masks -/

/-- The repeated one is invertible. Thus `w * S` masks a word when `w` is uniform. -/
theorem injective_sub_mul (hS : S = 1 + S <<< c) (X : BitVec K) :
    Function.Injective (fun w : BitVec K => X - w * S) := by
  intro w w' h
  have h : X - w * S = X - w' * S := h
  rw [BitVec.shiftLeft_eq_mul_twoPow] at hS
  linear_combination (w' - w) * hS - (1 - BitVec.twoPow K c) * h

/-- The table entry that the conversion reads is a bijective function of the random word. -/
theorem injective_entry (c : ℕ) (X : BitVec K) :
    Function.Injective (fun w : BitVec K => (low c (X - w) + w) ^^^ low c w) := by
  intro w w' h
  have hl (v : BitVec K) : low c ((low c (X - v) + v) ^^^ low c v) = low c X ^^^ low c v := by
    rw [low_xor, low_add_left, low_low le_rfl]
    congr 2
    exact BitVec.sub_add_cancel _ _
  have e : low c w = low c w' :=
    (BitVec.xor_right_inj (low c X)).mp ((hl w).symm.trans ((congrArg (low c) h).trans (hl w')))
  have hx : low c (X - w) = low c (X - w') := by
    have (v : BitVec K) : low c (X - v) = low c (X + -low c v) := by
      rw [BitVec.add_comm, ← low_add_left, low_neg, low_add_left]
      congr 1
      ring
    rw [this w, this w', e]
  have h : (low c (X - w) + w) ^^^ low c w = (low c (X - w') + w') ^^^ low c w' := h
  rw [e, hx] at h
  have h := (BitVec.xor_left_inj (low c w')).mp h
  exact (BitVec.add_right_inj _).mp h

/-- The chunks above the last chunk of the word `A`. The mask `b` hides them: they are a function
of `b - (e ≪ j)`, and the word `e` does not depend on `b`. -/
theorem high_eq {j : ℕ} (hc : c ≤ m) (hm : m ≤ K - j + c) (b Z : BitVec K) :
    low m (Z - (b >>> j) <<< c) ^^^ low c (low m (Z - (b >>> j) <<< c)) =
      low m ((-((b - (Z >>> c) <<< j) >>> j)) <<< c) := by
  have hZ : Z - (b >>> j) <<< c = low c Z ^^^ (Z >>> c - b >>> j) <<< c := by
    rw [← add_shl_eq_xor (low_low le_rfl Z)]
    have h := split c Z
    rw [BitVec.shiftLeft_eq_mul_twoPow] at h
    simp only [BitVec.shiftLeft_eq_mul_twoPow]
    linear_combination (-1 : BitVec K) * h
  have hb : b - (Z >>> c) <<< j = low j b ^^^ (b >>> j - Z >>> c) <<< j := by
    rw [← add_shl_eq_xor (low_low le_rfl b)]
    have h := split j b
    rw [BitVec.shiftLeft_eq_mul_twoPow] at h
    simp only [BitVec.shiftLeft_eq_mul_twoPow]
    linear_combination (-1 : BitVec K) * h
  have hr : (b - (Z >>> c) <<< j) >>> j = low (K - j) (b >>> j - Z >>> c) := by
    rw [← join_shr le_rfl (low_low le_rfl b), low_width, hb]
  rw [hr, hZ, join_low hc (low_low le_rfl Z), low_xor, low_low' hc,
    BitVec.xor_comm (low c Z), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  apply low_shl_congr hm
  rw [low_neg]
  congr 1
  ring

end Masking.Chunk
