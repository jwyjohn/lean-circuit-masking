/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.BitVec
public import Masking.Foundations.XorAffine

/-!
# Carry chains and borrow chains

Addition and subtraction modulo `2 ^ w` are not bitwise operations.
Bit `i` of `x + y` uses the carry into position `i`.
Bit `i` of `x - y` uses the borrow into position `i`.

The Lean core library has the carry chain `BitVec.carry`.
This file adds the borrow chain and the bit formulas that the conversion gadgets use.

## Main definitions

* `Masking.borrow x y i`: the borrow into bit position `i` in the subtraction `x - y`.

## Main statements

* `Masking.getLsbD_add_eq_carry`: bit `i` of `x + y`.
* `Masking.getLsbD_sub_eq_borrow`: bit `i` of `x - y`.
* `Masking.borrow_xor_self_succ`: the borrow chain of `(x ⊕ r) - r`. The bit `x_i` selects
  between `r_i` and the previous borrow. Thus the chain is XOR-affine in `r`.
  This is the algebraic fact behind Goubin's conversion.
-/

@[expose] public section

namespace Masking

variable {w : ℕ}

/-- The borrow into bit position `i` in the subtraction `x - y`. -/
def borrow (x y : BitVec w) : ℕ → Bool
  | 0 => false
  | i + 1 => (!x.getLsbD i && y.getLsbD i) || (!(x.getLsbD i ^^ y.getLsbD i) && borrow x y i)

@[simp]
theorem borrow_zero (x y : BitVec w) : borrow x y 0 = false := rfl

theorem borrow_succ (x y : BitVec w) (i : ℕ) :
    borrow x y (i + 1) =
      ((!x.getLsbD i && y.getLsbD i) || (!(x.getLsbD i ^^ y.getLsbD i) && borrow x y i)) := rfl

/-- Bit `i` of a sum: the XOR of the two input bits and of the carry. -/
theorem getLsbD_add_eq_carry (x y : BitVec w) (i : ℕ) (hi : i < w) :
    (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
  sorry

/-- The carry chain as a recurrence: the majority of the two input bits and the carry. -/
theorem carry_succ_eq_majority (x y : BitVec w) (i : ℕ) :
    BitVec.carry (i + 1) x y false =
      ((x.getLsbD i && y.getLsbD i) ||
        ((x.getLsbD i ^^ y.getLsbD i) && BitVec.carry i x y false)) := by
  sorry

/-- Bit `i` of a difference: the XOR of the two input bits and of the borrow. -/
theorem getLsbD_sub_eq_borrow (x y : BitVec w) (i : ℕ) (hi : i < w) :
    (x - y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ borrow x y i) := by
  sorry

/-- The borrow chain of `(x ⊕ r) - r`: bit `x_i` selects between `r_i` and the previous borrow. -/
theorem borrow_xor_self_succ (x r : BitVec w) (i : ℕ) :
    borrow (x ^^^ r) r (i + 1) = if x.getLsbD i then r.getLsbD i else borrow (x ^^^ r) r i := by
  sorry

/-- Each borrow bit of `(x ⊕ r) - r` is an XOR-affine function of `r`. -/
theorem borrow_xor_self_affine (x a b : BitVec w) (i : ℕ) :
    borrow (x ^^^ (a ^^^ b)) (a ^^^ b) i =
      (borrow (x ^^^ a) a i ^^ borrow (x ^^^ b) b i ^^ borrow x 0 i) := by
  sorry

/-- A subtraction of zero has no borrow. -/
theorem borrow_zero_right (x : BitVec w) (i : ℕ) : borrow x 0 i = false := by
  sorry

/-- The carry chain of `(x ⊕ r) + r`: bit `x_i` selects between the previous carry and `r_i`.
The selection is opposite to the selection in `borrow_xor_self_succ`. -/
theorem carry_xor_self_succ (x r : BitVec w) (i : ℕ) :
    BitVec.carry (i + 1) (x ^^^ r) r false =
      if x.getLsbD i then BitVec.carry i (x ^^^ r) r false else r.getLsbD i := by
  sorry

end Masking
