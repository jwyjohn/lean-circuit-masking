/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.MixCriterion
import Masking.Foundations.XorAffine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# A 3-SNI refresh of four shares with three random words and 18 gates

This file gives a refresh gadget with 4 Boolean shares and 3 random words of `k` bits. The gates are
gates of `wordSignature k`: XOR gates, left shifts, and right shifts. The gadget keeps the secret for
each `k` (`Masking.fourRefresh_implements`). It is 3-SNI for each word size `k ≥ 2`
(`Masking.fourRefresh_isSNI`). For `k = 1`, no correct 3-SNI refresh of 4 shares with 3 random words
over `wordSignature 1` exists (`Masking.word_one_refresh_not_isSNI`).

## The gadget

Let `x 0, …, x 3` be the input shares and `r 0, r 1, r 2` the random words. Let `M` be the linear
map `Masking.lfsrStep`. The gadget computes

* `y 0 = x 0 ⊕ r 0`, `y 1 = x 1 ⊕ r 1`, `y 2 = x 2 ⊕ r 2`;
* `w = (r 0 ⊕ M (y 1)) ⊕ (M (y 2) ⊕ r 2)`;
* `y 3 = ((w ⊕ (M (y 1) ⊕ r 1)) ⊕ M (y 2)) ⊕ x 3`.

The terms with `M` cancel. Thus `y 3 = x 3 ⊕ r 0 ⊕ r 1 ⊕ r 2`.

## The masks and the shares

The values of the four masks are `r 0`, `r 1`, `r 2`, and `r 0 ⊕ r 1 ⊕ r 2`. They are functions of the
random words only. But the computation of the last mask uses input shares:

* The gates 7, 8, 9, and 24 have an input share as an argument (the shares 0, 1, 2, and 3).
* The gates 10 to 13, 18, and 21 use the share 1 through the wire 8.
* The gates 14 to 17 and 19 use the share 2 through the wire 9.
* The gates 20, 22, and 23 use the shares 1 and 2. The wire 23 has the value `r 0 ⊕ r 1 ⊕ r 2`.

Thus only the three random inputs (the wires 4, 5, 6) do not use the shares, and a device cannot compute
the last mask of this circuit before it gets the shares. For `k = 2` this is necessary
(`Masking.not_isSNI_of_precomputesMasks`). For `k ≥ 3` the gadget `Masking.wideRefresh` computes
its masks before it reads the shares.

## The idea

The direct computation of `r 0 ⊕ r 1 ⊕ r 2` has the partial sum `r 0 ⊕ r 1`. This partial sum and
the outputs `y 0` and `y 1` give `x 0 ⊕ x 1`. The gadget goes around this partial sum.
In the terms of the outputs, `w = y 0 ⊕ M (y 1) ⊕ (M ⊕ 1) (y 2) ⊕ x 0 ⊕ x 2`. The coefficients of
the four outputs are `1`, `M`, `M ⊕ 1`, and `0`. All differences of two coefficients are `1`,
`M`, or `M ⊕ 1`. For `k ≥ 2` these maps are invertible. Thus the word `w` together with two output
shares gives no information. For one bit there are only two linear maps, `0` and `1`. Thus four
coefficients with invertible differences do not exist.

## The proof

The proof uses `Masking.IsMixRefresh.isSNI`. The condition of this criterion is a statement about
linear equations with the coefficients `0`, `1`, `M`, and `M ⊕ 1`. The solutions are in a table of
certificates. Each entry is a polynomial in `M`, in binary code. The kernel examines the table.
A search of this project gave the gadget and the table. The source is not a paper.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-! ### The linear map -/

/-- For `k ≥ 2`: one step of a linear feedback shift register. The word moves to the left by one
position, and the new lowest bit is the XOR of the two highest bits. For `k = 1` the map is the
identity. The circuit has four gates. -/
def lfsrStep (w : BitVec k) : BitVec k :=
  (w <<< 1) ^^^ ((w ^^^ (w <<< 1)) >>> (k - 1))

theorem lfsrStep_xor (v w : BitVec k) : lfsrStep (v ^^^ w) = lfsrStep v ^^^ lfsrStep w := by
  simp only [lfsrStep, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem lfsrStep_zero : lfsrStep (0 : BitVec k) = 0 :=
  IsXorLinear.map_zero lfsrStep_xor

private theorem getLsbD_step_zero (hk : 2 ≤ k) (w : BitVec k) :
    (lfsrStep w).getLsbD 0 = (w.getLsbD (k - 1) ^^ w.getLsbD (k - 2)) := by
  have h : k - 1 - 1 = k - 2 := by omega
  simp [lfsrStep, h, show 0 < k by omega, show k - 1 < k by omega, show ¬ k - 1 < 1 by omega]

private theorem getLsbD_step_succ (w : BitVec k) (j : ℕ) (hj : j + 1 < k) :
    (lfsrStep w).getLsbD (j + 1) = w.getLsbD j := by
  have h : k ≤ k - 1 + (j + 1) := by omega
  simp only [lfsrStep, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj,
    BitVec.getLsbD_of_ge w _ h, show ¬ k - 1 + (j + 1) < k by omega, show ¬ j + 1 < 1 by omega,
    Nat.add_sub_cancel, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.xor_false]

/-- For words of two or more bits, only the word zero has the value zero under `lfsrStep`. With the
XOR-linearity (`lfsrStep_xor`) the map is thus injective. -/
theorem eq_zero_of_lfsrStep (hk : 2 ≤ k) {w : BitVec k} (h : lfsrStep w = 0) : w = 0 := by
  have low : ∀ j, j + 1 < k → w.getLsbD j = false := fun j hj => by
    rw [← getLsbD_step_succ w j hj, h]
    simp
  have top := getLsbD_step_zero hk w
  rw [h, low (k - 2) (by omega)] at top
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases Nat.lt_or_ge (j + 1) k with hj' | hj'
  · rw [low j hj']
    simp
  · obtain rfl : j = k - 1 := by omega
    simpa using top.symm

/-- For words of two or more bits, only the word zero has the value zero under `w ↦ lfsrStep w ⊕ w`.
This map is XOR-linear. Thus it is injective. -/
theorem eq_zero_of_lfsrStep_xor (hk : 2 ≤ k) {w : BitVec k} (h : lfsrStep w ^^^ w = 0) :
    w = 0 := by
  have h : lfsrStep w = w := BitVec.xor_eq_zero_iff.mp h
  have all : ∀ j, j < k → w.getLsbD j = w.getLsbD 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega), ← getLsbD_step_succ w j hj, h]
  have low : w.getLsbD 0 = false := by
    have top := getLsbD_step_zero hk w
    rw [h, all (k - 1) (by omega), all (k - 2) (by omega), Bool.xor_self] at top
    exact top
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [all j hj, low]
  simp

/-- The product of the two maps is surjective, and only zero has the value zero. -/
private theorem exists_preimage (hk : 2 ≤ k) (v : BitVec k) :
    ∃ w, lfsrStep (w ^^^ lfsrStep w) = v ∧ (v = 0 → w = 0) := by
  have inj : ∀ w : BitVec k, lfsrStep (w ^^^ lfsrStep w) = 0 → w = 0 := fun w h =>
    eq_zero_of_lfsrStep_xor hk ((BitVec.xor_comm _ _).trans (eq_zero_of_lfsrStep hk h))
  have surj : Function.Surjective fun w : BitVec k => lfsrStep (w ^^^ lfsrStep w) := by
    refine Finite.injective_iff_surjective.mp fun a b h => ?_
    refine BitVec.xor_eq_zero_iff.mp (inj _ ?_)
    have e : (a ^^^ b) ^^^ lfsrStep (a ^^^ b) = (a ^^^ lfsrStep a) ^^^ (b ^^^ lfsrStep b) := by
      rw [lfsrStep_xor]
      ac_rfl
    rw [e, lfsrStep_xor]
    exact BitVec.xor_eq_zero_iff.mpr h
  obtain ⟨w, hw⟩ := surj v
  exact ⟨w, hw, fun h => inj w (hw.trans h)⟩

/-! ### The words of the gadget -/

/-- The mask of each output share, for an arbitrary addition `add`. -/
def fourMaskOf {α : Type*} (add : α → α → α) (r : Fin 3 → α) : Fin 4 → α
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => add (add (r 0) (r 1)) (r 2)

/-- The five words that use the shares and the random words, for an arbitrary addition `add` and an
arbitrary linear map `M`. The other wires of the gadget are functions of one share or of one mask. -/
def fourWordOf {α : Type*} (add : α → α → α) (M : α → α) (x : Fin 4 → α) (r : Fin 3 → α) :
    Fin 5 → α
  | 0 => add (r 0) (M (add (x 1) (r 1)))
  | 1 => add (M (add (x 2) (r 2))) (r 2)
  | 2 => add (add (r 0) (M (add (x 1) (r 1)))) (add (M (add (x 2) (r 2))) (r 2))
  | 3 => add (M (add (x 1) (r 1))) (r 1)
  | 4 => add (add (add (r 0) (M (add (x 1) (r 1)))) (add (M (add (x 2) (r 2))) (r 2)))
      (add (M (add (x 1) (r 1))) (r 1))

/-- The masks of the output shares. -/
def fourMask (i : Fin 4) (r : Fin 3 → BitVec k) : BitVec k := fourMaskOf (· ^^^ ·) r i

/-- The five words of the gadget that use the shares and the random words. -/
def fourWord (a : Fin 5) (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) : BitVec k :=
  fourWordOf (· ^^^ ·) lfsrStep x r a

theorem fourMask_xor (i : Fin 4) (r r' : Fin 3 → BitVec k) :
    fourMask i (fun q => r q ^^^ r' q) = fourMask i r ^^^ fourMask i r' := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => simp only [fourMask, fourMaskOf]; ac_rfl

theorem fourWord_xor (a : Fin 5) (x x' : Fin 4 → BitVec k) (r r' : Fin 3 → BitVec k) :
    fourWord a (fun i => x i ^^^ x' i) (fun q => r q ^^^ r' q) =
      fourWord a x r ^^^ fourWord a x' r' := by
  match a with
  | 0 => simp only [fourWord, fourWordOf, lfsrStep_xor]; ac_rfl
  | 1 => simp only [fourWord, fourWordOf, lfsrStep_xor]; ac_rfl
  | 2 => simp only [fourWord, fourWordOf, lfsrStep_xor]; ac_rfl
  | 3 => simp only [fourWord, fourWordOf, lfsrStep_xor]; ac_rfl
  | 4 => simp only [fourWord, fourWordOf, lfsrStep_xor]; ac_rfl

/-! ### Polynomials in the linear map

A number `p` is the code of a polynomial over `GF(2)`. Bit `i` of `p` is the coefficient of `X ^ i`.
The addition is the XOR. The multiplication by `X` is `2 * p`. -/

section Poly

/-- The value of the polynomial `p` in the map `lfsrStep`, applied to the word `v`. -/
def lfsrPoly (v : BitVec k) (p : ℕ) : BitVec k :=
  if p = 0 then 0 else (if p % 2 = 1 then v else 0) ^^^ lfsrStep (lfsrPoly v (p / 2))
termination_by p
decreasing_by omega

private theorem lfsrPoly_zero (v : BitVec k) : lfsrPoly v 0 = 0 := by
  rw [lfsrPoly]
  rfl

private theorem lfsrPoly_step (v : BitVec k) (p : ℕ) :
    lfsrPoly v p = (if p % 2 = 1 then v else 0) ^^^ lfsrStep (lfsrPoly v (p / 2)) := by
  by_cases h : p = 0
  · subst h
    change lfsrPoly v 0 = 0 ^^^ lfsrStep (lfsrPoly v 0)
    rw [lfsrPoly_zero, lfsrStep_zero]
    exact BitVec.xor_self.symm
  · conv_lhs => rw [lfsrPoly]
    simp only [h, ite_false]

private theorem lfsrPoly_two_mul (v : BitVec k) (p : ℕ) :
    lfsrPoly v (2 * p) = lfsrStep (lfsrPoly v p) := by
  rw [lfsrPoly_step, Nat.mul_mod_right, Nat.mul_div_cancel_left p (by decide)]
  exact BitVec.zero_xor

private theorem lfsrPoly_xor (v : BitVec k) (p q : ℕ) :
    lfsrPoly v (p ^^^ q) = lfsrPoly v p ^^^ lfsrPoly v q := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.zero_xor, lfsrPoly_zero]
      exact BitVec.zero_xor.symm
    · rw [lfsrPoly_step v (p ^^^ q), lfsrPoly_step v p, lfsrPoly_step v q, Nat.xor_div_two,
        ih (p / 2) (by omega) (q / 2), lfsrStep_xor]
      have e : (if (p ^^^ q) % 2 = 1 then v else 0) =
          (if p % 2 = 1 then v else 0) ^^^ (if q % 2 = 1 then v else 0) := by
        have hx := Nat.testBit_xor p q 0
        simp only [Nat.testBit_zero] at hx
        by_cases h : p % 2 = 1 <;> by_cases h' : q % 2 = 1 <;>
          simp only [h, h', decide_true, decide_false, Bool.xor_self, Bool.xor_false,
            Bool.false_xor, decide_eq_true_eq, decide_eq_false_iff_not] at hx <;>
          simp [hx, h, h']
      rw [e]
      ac_rfl

private theorem lfsrPoly_word_zero (p : ℕ) : lfsrPoly (0 : BitVec k) p = 0 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact lfsrPoly_zero _
    · rw [lfsrPoly_step, ih (p / 2) (by omega), lfsrStep_zero, ite_self]
      exact BitVec.xor_self

/-- The polynomial `6 = X ^ 2 + X` is the product of the two invertible factors. -/
private theorem lfsrPoly_six (v : BitVec k) : lfsrPoly v 6 = lfsrStep (v ^^^ lfsrStep v) := by
  have h1 : lfsrPoly v 1 = v := by
    rw [lfsrPoly_step]
    change v ^^^ lfsrStep (lfsrPoly v 0) = v
    rw [lfsrPoly_zero, lfsrStep_zero]
    exact BitVec.xor_zero
  have h2 : lfsrPoly v 2 = lfsrStep v := (lfsrPoly_two_mul v 1).trans (congrArg _ h1)
  have h3 : lfsrPoly v 3 = v ^^^ lfsrStep v := by
    have := lfsrPoly_xor v 1 2
    rw [h1, h2] at this
    exact this
  exact (lfsrPoly_two_mul v 3).trans (congrArg _ h3)

end Poly

/-! ### The certificates -/

/-- A certificate: a set of input shares, and for each input share `i` the polynomials
that give the change of the three random words for a change of the share `i`. -/
private structure FourCert where
  shares : List (Fin 4)
  change : Fin 4 → Fin 3 → ℕ

/-- A change of the input share `i` alone. The factor 6 is the code of `X ^ 2 + X`. -/
private def unitShare (i j : Fin 4) : ℕ := if j = i then 6 else 0

/-- The certificate `c` is correct for the words in `U` and the output shares in `O`. -/
private def FourCert.Works (c : FourCert) (U : Finset (Fin 5)) (O : Finset (Fin 4)) : Prop :=
  c.shares.length ≤ U.card ∧ ∀ i, i ∈ c.shares ∨
    ((∀ a ∈ U, fourWordOf (· ^^^ ·) (2 * ·) (unitShare i) (c.change i) a = 0) ∧
      ∀ j ∈ O, fourMaskOf (· ^^^ ·) (c.change i) j = unitShare i j)

private instance (c : FourCert) (U : Finset (Fin 5)) (O : Finset (Fin 4)) :
    Decidable (c.Works U O) := by
  unfold FourCert.Works
  infer_instance

/-- The table of certificates. -/
private def fourCerts : List FourCert :=
  [⟨[], ![![6, 0, 0], ![0, 6, 0], ![0, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 0, 6], ![0, 6, 6], ![0, 0, 0], ![0, 0, 6]]⟩,
    ⟨[], ![![6, 6, 0], ![0, 0, 0], ![0, 6, 6], ![0, 6, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![6, 6, 0], ![6, 0, 6], ![6, 0, 0]]⟩,
    ⟨[0], ![![0, 0, 0], ![0, 6, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 3, 0], ![0, 6, 0], ![0, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 3, 5], ![0, 6, 6], ![0, 0, 0], ![0, 0, 6]]⟩,
    ⟨[], ![![0, 0, 0], ![0, 6, 0], ![0, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![0, 6, 6], ![0, 0, 0], ![0, 0, 6]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![4, 2, 6], ![4, 2, 0]]⟩,
    ⟨[], ![![6, 0, 0], ![0, 6, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[2], ![![6, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 6, 0], ![0, 0, 0], ![0, 4, 4], ![0, 6, 0]]⟩,
    ⟨[2], ![![0, 0, 0], ![0, 6, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![6, 6, 0], ![4, 0, 4], ![6, 0, 0]]⟩,
    ⟨[2], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 6, 0]]⟩,
    ⟨[1], ![![6, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 0, 0], ![0, 4, 0], ![0, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 0, 6], ![0, 4, 4], ![0, 0, 0], ![0, 0, 6]]⟩,
    ⟨[1], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 6], ![0, 0, 0]]⟩,
    ⟨[1], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 6]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![6, 0, 6], ![6, 0, 0]]⟩,
    ⟨[], ![![6, 0, 2], ![0, 6, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 3, 0], ![0, 6, 0], ![0, 3, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 12, 10], ![0, 12, 12], ![0, 12, 12], ![0, 10, 12]]⟩,
    ⟨[], ![![0, 0, 0], ![5, 6, 3], ![6, 0, 6], ![5, 0, 3]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![6, 0, 6], ![4, 2, 0]]⟩,
    ⟨[], ![![6, 0, 2], ![0, 6, 2], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 6, 0], ![0, 0, 0], ![0, 6, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 6, 0], ![0, 0, 0], ![0, 6, 6], ![0, 5, 3]]⟩,
    ⟨[], ![![0, 0, 0], ![6, 6, 0], ![6, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![6, 6, 0], ![6, 0, 6], ![5, 0, 3]]⟩,
    ⟨[3], ![![0, 0, 0], ![0, 0, 0], ![0, 6, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 3, 0], ![0, 6, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[2], ![![0, 0, 0], ![4, 4, 0], ![0, 0, 0], ![4, 2, 0]]⟩,
    ⟨[0, 1], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![6, 3, 3], ![0, 6, 2], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![0, 6, 2], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![4, 2, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![4, 2, 6], ![6, 3, 3]]⟩,
    ⟨[], ![![6, 0, 0], ![0, 4, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[1], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[2], ![![0, 0, 0], ![0, 4, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![4, 0, 4], ![6, 0, 0]]⟩,
    ⟨[], ![![6, 6, 0], ![0, 0, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[2], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[2, 3], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]⟩,
    ⟨[1], ![![6, 0, 2], ![0, 0, 0], ![0, 0, 4], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![6, 0, 6], ![0, 0, 0]]⟩,
    ⟨[], ![![0, 0, 0], ![4, 4, 0], ![6, 0, 6], ![5, 0, 3]]⟩]

/-- The table has a correct certificate for each permitted pair of sets. -/
private theorem fourCerts_complete : ∀ (U : Finset (Fin 5)) (O : Finset (Fin 4)),
    U.card + O.card ≤ 3 → ∃ c ∈ fourCerts, c.Works U O := by
  decide +kernel

/-! ### From the certificates to the condition of the criterion -/

private theorem fourWordOf_map {α β : Type*} {add : α → α → α} {M : α → α} {add' : β → β → β}
    {M' : β → β} (h : α → β) (hadd : ∀ a b, h (add a b) = add' (h a) (h b))
    (hM : ∀ a, h (M a) = M' (h a)) (x : Fin 4 → α) (r : Fin 3 → α) (a : Fin 5) :
    h (fourWordOf add M x r a) = fourWordOf add' M' (fun i => h (x i)) (fun q => h (r q)) a := by
  match a with
  | 0 => simp only [fourWordOf, hadd, hM]
  | 1 => simp only [fourWordOf, hadd, hM]
  | 2 => simp only [fourWordOf, hadd, hM]
  | 3 => simp only [fourWordOf, hadd, hM]
  | 4 => simp only [fourWordOf, hadd, hM]

private theorem fourMaskOf_map {α β : Type*} {add : α → α → α} {add' : β → β → β}
    (h : α → β) (hadd : ∀ a b, h (add a b) = add' (h a) (h b)) (r : Fin 3 → α) (i : Fin 4) :
    h (fourMaskOf add r i) = fourMaskOf add' (fun q => h (r q)) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => simp only [fourMaskOf, hadd]

private theorem zero_xor_word (a : BitVec k) : 0 ^^^ a = a := BitVec.zero_xor

/-- The condition of the criterion holds for each word size `k ≥ 2`. -/
theorem four_mixIndependent (hk : 2 ≤ k) :
    MixIndependent (k := k) (m := 3) fourMask fourWord 3 := by
  intro U O hUO
  obtain ⟨c, -, hc, hw⟩ := fourCerts_complete U O hUO
  refine ⟨c.shares.toFinset, (List.toFinset_card_le _).trans hc, fun D hD => ?_⟩
  -- Write each change `D i` as a value of the polynomial 6.
  choose z hz hz0 using fun i => exists_preimage hk (D i)
  have hz0' : ∀ i ∈ c.shares, z i = 0 := fun i hi => hz0 i (hD i (List.mem_toFinset.mpr hi))
  -- The change of the random words for a change of the share `i` alone.
  let e (i : Fin 4) (q : Fin 3) : BitVec k := lfsrPoly (z i) (c.change i q)
  let d (i j : Fin 4) : BitVec k := lfsrPoly (z i) (unitShare i j)
  have words : ∀ a ∈ U, ∀ i, fourWord a (d i) (e i) = 0 := by
    intro a ha i
    have hom := fourWordOf_map (lfsrPoly (z i)) (lfsrPoly_xor (z i)) (lfsrPoly_two_mul (z i))
      (unitShare i) (c.change i) a
    refine hom.symm.trans ?_
    rcases hw i with hi | ⟨hi, -⟩
    · rw [hz0' i hi]
      exact lfsrPoly_word_zero _
    · rw [hi a ha]
      exact lfsrPoly_zero _
  have masks : ∀ j ∈ O, ∀ i, fourMask j (e i) = d i j := by
    intro j hj i
    have hom := fourMaskOf_map (lfsrPoly (z i)) (lfsrPoly_xor (z i)) (c.change i) j
    refine hom.symm.trans ?_
    rcases hw i with hi | ⟨-, hi⟩
    · rw [hz0' i hi, lfsrPoly_word_zero]
      change 0 = lfsrPoly (z i) (unitShare i j)
      rw [hz0' i hi, lfsrPoly_word_zero]
    · rw [hi j hj]
  -- The sum of the four changes.
  have sum : D = fun j => (d 0 j ^^^ d 1 j) ^^^ (d 2 j ^^^ d 3 j) := by
    have diag : ∀ j, d j j = D j := fun j => by
      change lfsrPoly (z j) (if j = j then 6 else 0) = D j
      rw [ite_eq_left rfl, lfsrPoly_six, hz]
    have off : ∀ i j, j ≠ i → d i j = 0 := fun i j h => by
      change lfsrPoly (z i) (if j = i then 6 else 0) = 0
      rw [ite_eq_right h, lfsrPoly_zero]
    funext j
    match j with
    | 0 => rw [diag 0, off 1 0 (by decide), off 2 0 (by decide), off 3 0 (by decide),
        Refresh4.xor_zero_word, Refresh4.xor_zero_word, Refresh4.xor_zero_word]
    | 1 => rw [diag 1, off 0 1 (by decide), off 2 1 (by decide), off 3 1 (by decide),
        zero_xor_word, Refresh4.xor_zero_word, Refresh4.xor_zero_word]
    | 2 => rw [diag 2, off 0 2 (by decide), off 1 2 (by decide), off 3 2 (by decide),
        Refresh4.xor_zero_word, Refresh4.xor_zero_word, zero_xor_word]
    | 3 => rw [diag 3, off 0 3 (by decide), off 1 3 (by decide), off 2 3 (by decide),
        zero_xor_word, zero_xor_word, zero_xor_word]
  refine ⟨fun q => (e 0 q ^^^ e 1 q) ^^^ (e 2 q ^^^ e 3 q), fun a ha => ?_, fun j hj => ?_⟩
  · rw [sum, fourWord_xor a (fun j => d 0 j ^^^ d 1 j) (fun j => d 2 j ^^^ d 3 j)
      (fun q => e 0 q ^^^ e 1 q) (fun q => e 2 q ^^^ e 3 q), fourWord_xor, fourWord_xor,
      words a ha, words a ha, words a ha, words a ha, Refresh4.xor_zero_word, Refresh4.xor_zero_word]
  · rw [sum, fourMask_xor j (fun q => e 0 q ^^^ e 1 q) (fun q => e 2 q ^^^ e 3 q), fourMask_xor,
      fourMask_xor, masks j hj, masks j hj, masks j hj, masks j hj]

/-! ### The circuit -/

/-- The gates of the refresh gadget. The wires 0 to 3 are the input shares. The wires 4, 5, 6 are
the random words. The output shares are the wires 7, 8, 9, and 24. -/
def fourRefreshGates (k : ℕ) : List (Netlist.Gate k) :=
  [(.xor, [0, 4]),          -- 7: `y 0`
    (.xor, [1, 5]),         -- 8: `y 1`
    (.xor, [2, 6]),         -- 9: `y 2`
    (.shl 1, [8]), (.xor, [8, 10]), (.shr (k - 1), [11]),
    (.xor, [10, 12]),       -- 13: `M (y 1)`
    (.shl 1, [9]), (.xor, [9, 14]), (.shr (k - 1), [15]),
    (.xor, [14, 16]),       -- 17: `M (y 2)`
    (.xor, [4, 13]),        -- 18: `r 0 ⊕ M (y 1)`
    (.xor, [17, 6]),        -- 19: `M (y 2) ⊕ r 2`
    (.xor, [18, 19]),       -- 20: `w`
    (.xor, [13, 5]),        -- 21: `M (y 1) ⊕ r 1`
    (.xor, [20, 21]),       -- 22
    (.xor, [22, 17]),       -- 23: `r 0 ⊕ r 1 ⊕ r 2`
    (.xor, [23, 3])]        -- 24: `y 3`

/-- The refresh gadget with 4 shares, 3 random words, and 18 gates. -/
def fourRefresh (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4 :=
  Netlist.circuit 4 3 k (fourRefreshGates k) [7, 8, 9, 24]

section Circuit

/-- The values of the wires of the gadget. -/
private def fourTable (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) (a : ℕ) : BitVec k :=
  [x 0, x 1, x 2, x 3, r 0, r 1, r 2,
    x 0 ^^^ r 0, x 1 ^^^ r 1, x 2 ^^^ r 2,
    (x 1 ^^^ r 1) <<< 1, (x 1 ^^^ r 1) ^^^ ((x 1 ^^^ r 1) <<< 1),
    ((x 1 ^^^ r 1) ^^^ ((x 1 ^^^ r 1) <<< 1)) >>> (k - 1), lfsrStep (x 1 ^^^ r 1),
    (x 2 ^^^ r 2) <<< 1, (x 2 ^^^ r 2) ^^^ ((x 2 ^^^ r 2) <<< 1),
    ((x 2 ^^^ r 2) ^^^ ((x 2 ^^^ r 2) <<< 1)) >>> (k - 1), lfsrStep (x 2 ^^^ r 2),
    fourWord 0 x r, fourWord 1 x r, fourWord 2 x r, fourWord 3 x r, fourWord 4 x r,
    fourMask 3 r, x 3 ^^^ fourMask 3 r].getD a 0

private theorem four_out_lt (k : ℕ) :
    ∀ a ∈ [7, 8, 9, 24], a < 1 * 4 + 3 + (fourRefreshGates k).length := by
  change ∀ a ∈ [7, 8, 9, 24], a < 25
  decide

private theorem four_ok (k : ℕ) : Netlist.Ok (1 * 4 + 3) (fourRefreshGates k) = true := by
  rfl

/-- The terms with the linear map cancel. -/
private theorem four_cancel (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) :
    fourMask 3 r = fourWord 4 x r ^^^ lfsrStep (x 2 ^^^ r 2) := by
  change (r 0 ^^^ r 1) ^^^ r 2 = (((r 0 ^^^ lfsrStep (x 1 ^^^ r 1)) ^^^
    (lfsrStep (x 2 ^^^ r 2) ^^^ r 2)) ^^^ (lfsrStep (x 1 ^^^ r 1) ^^^ r 1)) ^^^
    lfsrStep (x 2 ^^^ r 2)
  generalize lfsrStep (x 1 ^^^ r 1) = u
  generalize lfsrStep (x 2 ^^^ r 2) = v
  have c : (((r 0 ^^^ u) ^^^ (v ^^^ r 2)) ^^^ (u ^^^ r 1)) ^^^ v =
      (u ^^^ u) ^^^ ((v ^^^ v) ^^^ ((r 0 ^^^ r 1) ^^^ r 2)) := by ac_rfl
  rw [c, BitVec.xor_self, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor]

private theorem four_table (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) :
    Netlist.Table (fourTable x r) (1 * 4 + 3) (fourRefreshGates k) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    four_cancel x r, ?_, trivial⟩
  exact BitVec.xor_comm _ _

private theorem four_kind (a : ℕ) (ha : a < 25) :
    (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, fourTable x r a = g (x i)) ∨
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, fourTable x r a = g (x i ^^^ fourMask i r)) ∨
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, fourTable x r a = g (fourMask i r)) ∨
      (∃ b, ∃ g : BitVec k → BitVec k, ∀ x r, fourTable x r a = g (fourWord b x r)) := by
  interval_cases a
  · exact .inl ⟨0, id, fun _ _ => rfl⟩
  · exact .inl ⟨1, id, fun _ _ => rfl⟩
  · exact .inl ⟨2, id, fun _ _ => rfl⟩
  · exact .inl ⟨3, id, fun _ _ => rfl⟩
  · exact .inr (.inr (.inl ⟨0, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inl ⟨1, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inl ⟨2, id, fun _ _ => rfl⟩))
  · exact .inr (.inl ⟨0, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, fun w => w <<< 1, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, fun w => w ^^^ (w <<< 1), fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, fun w => (w ^^^ (w <<< 1)) >>> (k - 1), fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, lfsrStep, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, fun w => w <<< 1, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, fun w => w ^^^ (w <<< 1), fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, fun w => (w ^^^ (w <<< 1)) >>> (k - 1), fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, lfsrStep, fun _ _ => rfl⟩)
  · exact .inr (.inr (.inr ⟨0, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inr ⟨1, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inr ⟨2, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inr ⟨3, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inr ⟨4, id, fun _ _ => rfl⟩))
  · exact .inr (.inr (.inl ⟨3, id, fun _ _ => rfl⟩))
  · exact .inr (.inl ⟨3, id, fun _ _ => rfl⟩)

private theorem four_form (k : ℕ) :
    IsMixRefresh (n := 4) (m := 3) ((fourRefresh k).toGadget (wordInterp k)) fourMask
      fourWord := by
  refine Netlist.isMixRefresh_of_table (four_ok k) rfl (four_out_lt k) fourTable ?_ ?_ four_table
    _ _ ?_ four_kind 0 fourMask_xor fourWord_xor
  · intro x r i
    fin_cases i <;> rfl
  · intro x r q
    fin_cases q <;> rfl
  · intro x r i
    fin_cases i <;> rfl

end Circuit

/-! ### Statements about the gadget -/

/-- The gates of the gadget are well-formed. -/
theorem fourRefresh_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 4 4 1 3
      (Netlist.body 4 3 k (fourRefreshGates k) [7, 8, 9, 24]) = true :=
  Netlist.buildOk (four_ok k) rfl (four_out_lt k)

/-- The gadget has 18 gates for each word size. -/
theorem fourRefresh_size (k : ℕ) : (fourRefresh k).size = 18 :=
  Netlist.size_eq (four_ok k)

/-- The gadget uses 3 random words. -/
theorem fourRefresh_randCount (k : ℕ) : (fourRefresh k).randCount = 3 := rfl

/-- The gadget keeps the secret, for each word size. -/
theorem fourRefresh_implements (k : ℕ) :
    Implements ((fourRefresh k).toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k)
      (fun s _ => s 0) := by
  intro x (r : Fin 3 → BitVec k) l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  have h : ((fourRefresh k).toGadget (wordInterp k)).output x r 0 =
      fun i => x 0 i ^^^ fourMask i r := funext fun i => (four_form k).output i x r
  have hz : xorSum (fun i => fourMask i r) = 0 := by
    simp only [xorSum_succ, xorSum_zero]
    change r 0 ^^^ (r 1 ^^^ (r 2 ^^^ (((r 0 ^^^ r 1) ^^^ r 2) ^^^ 0#k))) = 0
    rw [BitVec.xor_zero, ← BitVec.xor_assoc, ← BitVec.xor_assoc]
    exact BitVec.xor_self
  change xorSum _ = xorSum _
  rw [h, xorSum_xor, hz]
  exact BitVec.xor_zero

/-- **A 3-SNI refresh of 4 shares with 3 random words and 18 gates.** The statement holds for each
word size `k ≥ 2`. -/
theorem fourRefresh_isSNI (k : ℕ) (hk : 2 ≤ k) :
    IsSNI ((fourRefresh k).toGadget (wordInterp k)) 3 :=
  (four_form k).isSNI (four_mixIndependent hk)

end Masking
