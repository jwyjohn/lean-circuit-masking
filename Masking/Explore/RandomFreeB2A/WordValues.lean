/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin

/-!
# The values of the word-level conversion

This file has no circuit. It gives the functions that the wires of the circuit
`Masking.RandomFreeB2A.wordB2A` compute, and it shows that the value of each wire is safe.

## The method

The secret `s` is fixed and the first share `a` is uniform. The second share is `a ⊕ s`.
A value is safe if it is one fixed function of an injective function `T s` of `a`
(`Masking.RandomFreeB2A.safeWord_of_injective`).

The main source of injective functions is `Masking.RandomFreeB2A.injective_xor_causal`:
if bit `i` of `f a` uses the bits of `a` below `i` only, then `a ↦ a ⊕ f a` is injective.
The borrow word of a subtraction has this property.

## Main definitions

* `Masking.RandomFreeB2A.clearLow`, `Masking.RandomFreeB2A.lowBit`: a word without its bit 0, and
  bit 0 as a word.
* `Masking.RandomFreeB2A.wordW`, `Masking.RandomFreeB2A.wordV`: the two branches of the last
  selection.
* `Masking.RandomFreeB2A.SafeWord`: the distribution of a value does not depend on the secret.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

variable {k : ℕ}

/-! ### Bit 0 of a word -/

/-- The word `x` with bit 0 set to 0. -/
def clearLow (x : BitVec k) : BitVec k := x &&& ~~~1#k

/-- Bit 0 of `x` as a word: 0 or 1. -/
def lowBit (x : BitVec k) : BitVec k := x ^^^ clearLow x

theorem getLsbD_clearLow (x : BitVec k) (i : ℕ) :
    (clearLow x).getLsbD i = (x.getLsbD i && !decide (i = 0)) := by
  by_cases hi : i < k
  · simp [clearLow, hi]
  · simp [clearLow, BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hi)]

theorem getLsbD_lowBit (x : BitVec k) (i : ℕ) :
    (lowBit x).getLsbD i = (x.getLsbD i && decide (i = 0)) := by
  rw [lowBit, BitVec.getLsbD_xor, getLsbD_clearLow]
  cases x.getLsbD i <;> simp

theorem lowBit_congr {x y : BitVec k} (h : x.getLsbD 0 = y.getLsbD 0) : lowBit x = lowBit y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_lowBit, getLsbD_lowBit]
  by_cases hi : i = 0
  · rw [hi, h]
  · simp [hi]

theorem lowBit_of_false {x : BitVec k} (h : x.getLsbD 0 = false) : lowBit x = 0#k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_lowBit]
  by_cases hi : i = 0
  · simp [hi, h]
  · simp [hi]

theorem lowBit_of_true {x : BitVec k} (h : x.getLsbD 0 = true) : lowBit x = 1#k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hk
  rw [getLsbD_lowBit, BitVec.getLsbD_one]
  by_cases hi : i = 0
  · simp [hi, h, show 0 < k by omega]
  · simp [hi]

/-- The addition of two words with no common bit is the XOR. -/
theorem add_eq_xor_of_disjoint {x y : BitVec k} (h : x &&& y = 0#k) : x + y = x ^^^ y := by
  rw [BitVec.add_eq_or_of_and_eq_zero x y h]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

theorem shiftLeft_one_eq_add (x : BitVec k) : x <<< 1 = x + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  congr 1
  omega

/-! ### Causal functions -/

/-- The words `x` and `y` have the same bits below `i`. -/
def AgreeBelow (i : ℕ) (x y : BitVec k) : Prop := ∀ j < i, x.getLsbD j = y.getLsbD j

/-- If bit `i` of `f a` uses the bits of `a` below `i` only, then `a ↦ a ⊕ f a` is injective. -/
theorem injective_xor_causal {f : BitVec k → BitVec k}
    (h : ∀ a b i, AgreeBelow i a b → (f a).getLsbD i = (f b).getLsbD i) :
    Function.Injective fun a => a ^^^ f a := by
  intro a b hab
  have all (i : ℕ) : a.getLsbD i = b.getLsbD i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have e := congrArg (·.getLsbD i) hab
      simp only [BitVec.getLsbD_xor, h a b i ih] at e
      revert e
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases (f b).getLsbD i <;> simp
  exact BitVec.eq_of_getLsbD_eq fun i _ => all i

/-- The word of the borrows of `(x ⊕ y) - y`. -/
def borrowWord (x y : BitVec k) : BitVec k := x ^^^ goubinPhi x y

theorem getLsbD_borrowWord (x y : BitVec k) (i : ℕ) (hi : i < k) :
    (borrowWord x y).getLsbD i = borrow (x ^^^ y) y i := by
  rw [borrowWord, BitVec.getLsbD_xor, getLsbD_goubinPhi _ _ i hi]
  cases x.getLsbD i <;> simp

theorem goubinPhi_eq_xor_borrowWord (x y : BitVec k) : goubinPhi x y = x ^^^ borrowWord x y := by
  simp [borrowWord, ← BitVec.xor_assoc]

theorem borrow_congr {x x' y y' : BitVec k} (i : ℕ) (hx : AgreeBelow i x x')
    (hy : AgreeBelow i y y') : borrow (x ^^^ y) y i = borrow (x' ^^^ y') y' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [borrow_xor_self_succ, borrow_xor_self_succ, hx i (Nat.lt_succ_self i),
      hy i (Nat.lt_succ_self i), ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
        fun j hj => hy j (Nat.lt_succ_of_lt hj)]

theorem borrowWord_congr {x x' y y' : BitVec k} (i : ℕ) (hx : AgreeBelow i x x')
    (hy : AgreeBelow i y y') : (borrowWord x y).getLsbD i = (borrowWord x' y').getLsbD i := by
  by_cases hi : i < k
  · rw [getLsbD_borrowWord _ _ i hi, getLsbD_borrowWord _ _ i hi, borrow_congr i hx hy]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi),
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]

theorem getLsbD_borrowWord_zero (x y : BitVec k) : (borrowWord x y).getLsbD 0 = false := by
  by_cases hk : 0 < k
  · rw [getLsbD_borrowWord _ _ 0 hk, borrow_zero]
  · exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk)

theorem AgreeBelow.clearLow {i : ℕ} {x y : BitVec k} (h : AgreeBelow i x y) :
    AgreeBelow i (clearLow x) (clearLow y) := fun j hj => by
  rw [getLsbD_clearLow, getLsbD_clearLow, h j hj]

theorem AgreeBelow.xor {i : ℕ} {x x' y y' : BitVec k} (h : AgreeBelow i x x')
    (h' : AgreeBelow i y y') : AgreeBelow i (x ^^^ y) (x' ^^^ y') := fun j hj => by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, h j hj, h' j hj]

theorem AgreeBelow.refl (i : ℕ) (x : BitVec k) : AgreeBelow i x x := fun _ _ => rfl

theorem AgreeBelow.shl {i : ℕ} {x y : BitVec k} (h : AgreeBelow i x y) :
    AgreeBelow (i + 1) (x <<< 1) (y <<< 1) := fun j hj => by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h0 : j = 0
  · simp [h0]
  · rw [h (j - 1) (by omega)]

theorem AgreeBelow.mono {i j : ℕ} {x y : BitVec k} (h : AgreeBelow i x y) (hj : j ≤ i) :
    AgreeBelow j x y := fun l hl => h l (Nat.lt_of_lt_of_le hl hj)

/-! ### The two branches -/

/-- The conversion for the words without bit 0, with bit 0 of `a` added:
`W = a - 2 * (a ∧ clearLow r)`. This is the result if bit 0 of `a` is 0. -/
def wordW (a r : BitVec k) : BitVec k := a ^^^ borrowWord (clearLow a) (clearLow r)

/-- The value `W - 2 * r_0`. This is the result if bit 0 of `a` is 1. -/
def wordV (a r : BitVec k) : BitVec k := wordW a r - lowBit r <<< 1

theorem getLsbD_wordW_zero (a r : BitVec k) : (wordW a r).getLsbD 0 = a.getLsbD 0 := by
  rw [wordW, BitVec.getLsbD_xor, getLsbD_borrowWord_zero, Bool.xor_false]

theorem getLsbD_wordV_zero (a r : BitVec k) : (wordV a r).getLsbD 0 = a.getLsbD 0 := by
  by_cases hk : 0 < k
  · rw [wordV, getLsbD_sub_eq_borrow _ _ 0 hk, getLsbD_wordW_zero, BitVec.getLsbD_shiftLeft]
    simp
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk),
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk)]

/-- Goubin's identity with the mask `a <<< 1` gives `W`. -/
theorem wordW_eq (a r : BitVec k) :
    goubinPhi (clearLow a) (a <<< 1 ^^^ clearLow r) ^^^ (goubinPhi (clearLow a) (a <<< 1) ^^^ a) =
      wordW a r := by
  rw [goubinPhi_xor, wordW, borrowWord]
  have e (p q u v : BitVec k) : p ^^^ q ^^^ u ^^^ (q ^^^ v) = v ^^^ (p ^^^ u) ^^^ (q ^^^ q) := by
    ac_rfl
  rw [e]
  simp

/-- Bit 0 of `r` has no effect on the borrows if bit 0 of `a` is 0. -/
theorem wordW_of_even {a : BitVec k} (r : BitVec k) (h : a.getLsbD 0 = false) :
    wordW a r = goubinPhi a r := by
  have ha : clearLow a = a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [getLsbD_clearLow]
    by_cases hi : i = 0
    · simp [hi, h]
    · simp [hi]
  rw [wordW, goubinPhi_eq_xor_borrowWord, ha]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_borrowWord _ _ i hi, getLsbD_borrowWord _ _ i hi]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [borrow_xor_self_succ, borrow_xor_self_succ, ih, getLsbD_clearLow]
    by_cases hi : i = 0
    · simp [hi, h]
    · simp [hi]

theorem clearLow_and_lowBit (x y : BitVec k) : clearLow x &&& lowBit y = 0#k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, getLsbD_clearLow, getLsbD_lowBit, BitVec.getLsbD_zero]
  by_cases hi : i = 0 <;> simp [hi]

theorem clearLow_xor (x y : BitVec k) : clearLow (x ^^^ y) = clearLow x ^^^ clearLow y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [getLsbD_clearLow, BitVec.getLsbD_xor]
  by_cases hi : i = 0 <;> simp [hi]

theorem clearLow_add_lowBit (x : BitVec k) : clearLow x + lowBit x = x := by
  rw [add_eq_xor_of_disjoint (clearLow_and_lowBit x x), lowBit, BitVec.xor_comm x,
    ← BitVec.xor_assoc]
  simp

theorem lowBit_xor (x y : BitVec k) : lowBit (x ^^^ y) = lowBit x ^^^ lowBit y := by
  rw [lowBit, clearLow_xor, lowBit, lowBit]
  ac_rfl

/-- If bit 0 of `a` is 1, the result is `V`. -/
theorem wordV_of_odd {a : BitVec k} (r : BitVec k) (h : a.getLsbD 0 = true) :
    wordV a r = goubinPhi a r := by
  have hl : lowBit a = 1#k := lowBit_of_true h
  -- The word `Φ (clearLow a) (clearLow r)` has bit 0 equal to 0.
  have hz : goubinPhi (clearLow a) (clearLow r) =
      clearLow (goubinPhi (clearLow a) (clearLow r)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [getLsbD_clearLow]
    by_cases hi : i = 0
    · rw [hi, goubinPhi_eq_xor_borrowWord, BitVec.getLsbD_xor, getLsbD_borrowWord_zero,
        getLsbD_clearLow]
      simp
    · simp [hi]
  have hw : wordW a r = goubinPhi (clearLow a) (clearLow r) + lowBit a := by
    rw [hz, add_eq_xor_of_disjoint (clearLow_and_lowBit _ _), ← hz, wordW, borrowWord, lowBit]
    ac_rfl
  have hx : a ^^^ r = (clearLow a ^^^ clearLow r) + (lowBit a ^^^ lowBit r) := by
    rw [← clearLow_xor, ← lowBit_xor, clearLow_add_lowBit]
  have hr : goubinPhi a r = goubinPhi (clearLow a) (clearLow r) +
      ((lowBit a ^^^ lowBit r) - lowBit r) := by
    calc goubinPhi a r = (a ^^^ r) - r := rfl
      _ = (clearLow a ^^^ clearLow r) + (lowBit a ^^^ lowBit r) -
          (clearLow r + lowBit r) := by rw [hx, clearLow_add_lowBit]
      _ = _ := by
        rw [goubinPhi]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        ac_rfl
  have hb : (1#k ^^^ lowBit r) - lowBit r = 1#k - lowBit r <<< 1 := by
    cases h0 : r.getLsbD 0 with
    | false => simp [lowBit_of_false h0]
    | true =>
      rw [lowBit_of_true h0, shiftLeft_one_eq_add]
      simp [BitVec.sub_eq_add_neg]
  rw [wordV, hw, hr, hl, hb]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-- The last selection gives Goubin's function for each `a`. -/
theorem select_eq (a r : BitVec k) :
    (wordV a r &&& -lowBit a) ^^^ (wordW a r &&& ~~~(-lowBit a)) = goubinPhi a r := by
  cases h : a.getLsbD 0 with
  | false =>
    rw [lowBit_of_false h, wordW_of_even r h]
    simp
  | true =>
    rw [lowBit_of_true h, wordV_of_odd r h, BitVec.neg_one_eq_allOnes]
    simp

/-! ### Safe values -/

/-- The distribution of `f a r` does not depend on the secret `s = a ⊕ r`. The share `a` is
uniform. -/
def SafeWord (f : BitVec k → BitVec k → BitVec k) : Prop :=
  ∀ s s' : BitVec k, SameDist (fun a => f a (a ^^^ s)) (fun a => f a (a ^^^ s'))

/-- A value is safe if it is one fixed function `g` of an injective function of the first
share. The injective function can depend on the secret. -/
theorem safeWord_of_injective {f : BitVec k → BitVec k → BitVec k}
    (T : BitVec k → BitVec k → BitVec k) (hT : ∀ s, Function.Injective (T s))
    (g : BitVec k → BitVec k) (h : ∀ s a, f a (a ^^^ s) = g (T s a)) : SafeWord f := by
  have hs (s : BitVec k) : SameDist (fun a => f a (a ^^^ s)) g :=
    sameDist_of_equiv (Equiv.ofBijective _ (hT s).bijective_of_finite) fun a => (h s a).symm
  exact fun s s' => (hs s).trans (hs s').symm

theorem xor_right_injective (s : BitVec k) : Function.Injective fun a : BitVec k => a ^^^ s :=
  fun _ _ h => (BitVec.xor_left_inj s).mp h

/-- A function of the first share is safe. -/
theorem safeWord_first (g : BitVec k → BitVec k) : SafeWord fun a _ => g a :=
  safeWord_of_injective (fun _ a => a) (fun _ => Function.injective_id) g fun _ _ => rfl

/-- A function of the second share is safe. -/
theorem safeWord_second (g : BitVec k → BitVec k) : SafeWord fun _ r => g r :=
  safeWord_of_injective (fun s a => a ^^^ s) xor_right_injective g fun _ _ => rfl

/-- The masked second share. The mask is the first share, shifted by one position. -/
theorem safeWord_masked : SafeWord fun a r : BitVec k => a <<< 1 ^^^ clearLow r := by
  apply safeWord_of_injective (fun s a => a ^^^ (a <<< 1 ^^^ s)) _ clearLow
  · intro s a
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [getLsbD_clearLow, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases hi : i = 0
    · simp [hi]
    · cases a.getLsbD i <;> simp [hi]
  · intro s
    apply injective_xor_causal
    intro a b i h
    exact h.shl.xor (AgreeBelow.refl _ s) i (Nat.lt_succ_self i)

/-- The XOR with the first share removes the first share at each position. The mask stays. -/
theorem safeWord_unmasked :
    SafeWord fun a r : BitVec k => clearLow a ^^^ (a <<< 1 ^^^ clearLow r) := by
  apply safeWord_of_injective (fun s a => a ^^^ clearLow s >>> 1)
    (fun s => xor_right_injective _) (· <<< 1)
  intro s a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_clearLow, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h0 : i = 0
  · simp [h0]
  · rw [show 1 + (i - 1) = i by omega]
    simp [h0, hi, show ¬ i < 1 by omega]
    cases a.getLsbD i <;> cases a.getLsbD (i - 1) <;> simp

/-- The subtraction is safe because the borrow into the position `i` uses the bits of the first
share below `i` only. -/
theorem safeWord_phi :
    SafeWord fun a r : BitVec k => goubinPhi (clearLow a) (a <<< 1 ^^^ clearLow r) := by
  apply safeWord_of_injective
    (fun s a => a ^^^ borrowWord (clearLow a) (a <<< 1 ^^^ clearLow (a ^^^ s))) _ clearLow
  · intro s a
    rw [goubinPhi_eq_xor_borrowWord, clearLow_xor]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [getLsbD_clearLow]
    by_cases hi : i = 0
    · rw [hi, BitVec.getLsbD_xor, getLsbD_borrowWord_zero, getLsbD_clearLow]
      simp
    · simp [hi, getLsbD_clearLow]
  · intro s
    apply injective_xor_causal
    intro a b i h
    exact borrowWord_congr i h.clearLow
      ((h.shl.mono (Nat.le_succ i)).xor (h.xor (AgreeBelow.refl _ s)).clearLow)

theorem wordW_injective (s : BitVec k) : Function.Injective fun a => wordW a (a ^^^ s) := by
  apply injective_xor_causal
  intro a b i h
  exact borrowWord_congr i h.clearLow (h.xor (AgreeBelow.refl _ s)).clearLow

theorem wordV_injective (s : BitVec k) : Function.Injective fun a => wordV a (a ^^^ s) := by
  intro a b h
  have h0 : a.getLsbD 0 = b.getLsbD 0 := by
    rw [← getLsbD_wordV_zero a (a ^^^ s), ← getLsbD_wordV_zero b (b ^^^ s)]
    exact congrArg (·.getLsbD 0) h
  have hl : lowBit (a ^^^ s) = lowBit (b ^^^ s) := lowBit_congr (by simp [h0])
  apply wordW_injective s
  simp only [wordV, hl] at h
  exact (BitVec.sub_left_inj _).mp h

/-- The branch `W` and each function of it are safe. -/
theorem safeWord_wordW (g : BitVec k → BitVec k) : SafeWord fun a r => g (wordW a r) :=
  safeWord_of_injective _ wordW_injective g fun _ _ => rfl

/-- The branch `V` and each function of it are safe. -/
theorem safeWord_wordV (g : BitVec k → BitVec k) : SafeWord fun a r => g (wordV a r) :=
  safeWord_of_injective _ wordV_injective g fun _ _ => rfl

/-- The selected branch `V` is safe, because the selector is bit 0 of `V`. -/
theorem safeWord_selectV : SafeWord fun a r : BitVec k => wordV a r &&& -lowBit a := by
  have e : (fun a r : BitVec k => wordV a r &&& -lowBit a) =
      fun a r => (fun v => v &&& -lowBit v) (wordV a r) := by
    funext a r
    simp only [lowBit_congr (getLsbD_wordV_zero a r)]
  rw [e]
  exact safeWord_wordV fun v => v &&& -lowBit v

/-- The selected branch `W` is safe, because the selector is bit 0 of `W`. -/
theorem safeWord_selectW : SafeWord fun a r : BitVec k => wordW a r &&& ~~~(-lowBit a) := by
  have e : (fun a r : BitVec k => wordW a r &&& ~~~(-lowBit a)) =
      fun a r => (fun w => w &&& ~~~(-lowBit w)) (wordW a r) := by
    funext a r
    simp only [lowBit_congr (getLsbD_wordW_zero a r)]
  rw [e]
  exact safeWord_wordW fun w => w &&& ~~~(-lowBit w)

/-- The result `s - r` is safe. -/
theorem safeWord_result : SafeWord (goubinPhi (k := k)) := by
  apply safeWord_of_injective (fun s a => s - (a ^^^ s)) _ id
  · intro s a
    have e : a ^^^ (a ^^^ s) = s := by simp [← BitVec.xor_assoc]
    rw [goubinPhi, e]
    rfl
  · intro s a b h
    exact xor_right_injective s ((BitVec.sub_right_inj s).mp h)

end Masking.RandomFreeB2A
