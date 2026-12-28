/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.DeriveFintype -- shake: keep

/-!
# Gate bases for masked circuits

A gate basis is a CSLib `Signature` (operation symbols with arities) together with an
`Interpretation` on a carrier type.
This file gives the three bases that masking research uses.

## Main definitions

* `Masking.boolSignature`, `Masking.boolInterp`: the bit-level basis (XOR, AND, NOT, constants)
  on `Bool`. This is the model of Ishai, Sahai and Wagner.
* `Masking.wordSignature k`, `Masking.wordInterp k`: the word-level basis on `BitVec k`.
  It has the bitwise operations and the arithmetic operations modulo `2 ^ k`.
  This is the model of Goubin, of Coron, and of Bettale, Coron and Zeitoun.
* `Masking.modSignature q`, `Masking.modInterp q`: the arithmetic basis on `ZMod q`.
* `Masking.WordOp.IsXorAffine`, `Masking.WordOp.IsAddAffine`, `Masking.ModOp.IsAddAffine`:
  fixed lists of affine operation symbols for the cost measures.

## Implementation notes

The cost of a circuit depends on the basis. A word-level gate costs one unit for each width `k`.
Thus "the cost does not depend on `k`" is a statement about the word-level basis.
An operation outside a list can still be affine. For example, one-bit subtraction is XOR.
For share-wise evaluation, distribute each affine constant across the shares so that
they decode to that constant.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Bit-level basis -/

/-- Operations of the bit-level basis. -/
inductive BoolOp where
  /-- A Boolean constant. -/
  | const (value : Bool)
  /-- Negation. -/
  | not
  /-- Exclusive OR. -/
  | xor
  /-- Conjunction. -/
  | and
  deriving DecidableEq, Fintype

/-- The bit-level signature. -/
abbrev boolSignature : Signature where
  Op := BoolOp
  Arity
    | .const _ => 0
    | .not => 1
    | .xor | .and => 2

/-- The usual interpretation of the bit-level basis. -/
def boolInterp : Interpretation boolSignature Bool
  | .const b, _ => b
  | .not, x => !x 0
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1

/-- The bit operations that are affine over `GF(2)`. -/
def BoolOp.IsXorAffine : BoolOp → Bool
  | .const _ | .not | .xor => true
  | .and => false

/-! ### Word-level basis -/

/-- Operations of the word-level basis on `k`-bit words. -/
inductive WordOp (k : ℕ) where
  /-- A constant word. -/
  | const (value : BitVec k)
  /-- Bitwise complement. -/
  | not
  /-- Arithmetic negation modulo `2 ^ k`. -/
  | neg
  /-- Left shift by a constant number of positions. -/
  | shl (amount : ℕ)
  /-- Logical right shift by a constant number of positions. -/
  | shr (amount : ℕ)
  /-- Bitwise exclusive OR. -/
  | xor
  /-- Bitwise conjunction. -/
  | and
  /-- Bitwise disjunction. -/
  | or
  /-- Addition modulo `2 ^ k`. -/
  | add
  /-- Subtraction modulo `2 ^ k`. -/
  | sub
  deriving DecidableEq

/-- The word-level signature. -/
abbrev wordSignature (k : ℕ) : Signature where
  Op := WordOp k
  Arity
    | .const _ => 0
    | .not | .neg | .shl _ | .shr _ => 1
    | .xor | .and | .or | .add | .sub => 2

/-- The usual interpretation of the word-level basis. -/
def wordInterp (k : ℕ) : Interpretation (wordSignature k) (BitVec k)
  | .const c, _ => c
  | .not, x => ~~~(x 0)
  | .neg, x => -(x 0)
  | .shl s, x => x 0 <<< s
  | .shr s, x => x 0 >>> s
  | .xor, x => x 0 ^^^ x 1
  | .and, x => x 0 &&& x 1
  | .or, x => x 0 ||| x 1
  | .add, x => x 0 + x 1
  | .sub, x => x 0 - x 1

/-- Select the word symbols treated as affine over `GF(2)` at every width. -/
def WordOp.IsXorAffine {k : ℕ} : WordOp k → Bool
  | .const _ | .not | .shl _ | .shr _ | .xor => true
  | .neg | .and | .or | .add | .sub => false

/-- Select the word symbols treated as affine for addition modulo `2 ^ k`.
The list excludes bitwise complement even though it is affine. -/
def WordOp.IsAddAffine {k : ℕ} : WordOp k → Bool
  | .const _ | .neg | .shl _ | .add | .sub => true
  | .not | .shr _ | .xor | .and | .or => false

/-- The bitwise complement is the subtraction from the all-ones word.
Thus `not` is affine for arithmetic masking also, but `IsAddAffine` does not include it. -/
theorem not_eq_allOnes_sub {k : ℕ} (x : BitVec k) : ~~~x = BitVec.allOnes k - x := by
  exact (BitVec.allOnes_sub_eq_not x).symm

/-! ### Arithmetic basis modulo `q` -/

/-- Operations of the arithmetic basis on `ZMod q`. -/
inductive ModOp (q : ℕ) where
  /-- A constant. -/
  | const (value : ZMod q)
  /-- Negation. -/
  | neg
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  deriving DecidableEq

/-- The arithmetic signature modulo `q`. -/
abbrev modSignature (q : ℕ) : Signature where
  Op := ModOp q
  Arity
    | .const _ => 0
    | .neg => 1
    | .add | .sub | .mul => 2

/-- The usual interpretation of the arithmetic basis. -/
def modInterp (q : ℕ) : Interpretation (modSignature q) (ZMod q)
  | .const c, _ => c
  | .neg, x => -(x 0)
  | .add, x => x 0 + x 1
  | .sub, x => x 0 - x 1
  | .mul, x => x 0 * x 1

/-- Select a fixed list of affine symbols over `ZMod q`.
It excludes multiplication even at `q = 1`, where every map is constant. -/
def ModOp.IsAddAffine {q : ℕ} : ModOp q → Bool
  | .const _ | .neg | .add | .sub => true
  | .mul => false

end Masking
