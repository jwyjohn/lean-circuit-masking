/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Degree witnesses and bit circuits

The low three bits of a packed input are the first operand. The next three bits
are the second operand. A derivative direction selects one input bit.
-/

namespace MaskingTest.Review.X2

open Masking

private def topAdd (w : BitVec 6) : BitVec 1 :=
  BitVec.ofBool ((w.setWidth 3 + (w >>> 3).setWidth 3).msb)

private def topPhi (w : BitVec 6) : BitVec 1 :=
  BitVec.ofBool (goubinPhi (w.setWidth 3) ((w >>> 3).setWidth 3)).msb

example : ¬ HasXorDegreeLE 2 topAdd := by
  intro h
  exact (by decide : xorDerivs [1, 2, 8] topAdd 0 ≠ 0) (h [1, 2, 8] rfl 0)

example : ¬ HasXorDegreeLE 2 topPhi := by
  intro h
  exact (by decide : xorDerivs [1, 2, 8] topPhi 0 ≠ 0) (h [1, 2, 8] rfl 0)

example : ∀ x y z : Bool,
    ((x && y) || ((x ^^ y) && z)) = (((x ^^ z) && (y ^^ z)) ^^ z) := by decide

example : ∀ x y : BitVec 2, (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  decide

/-- Pack the column at share index j. Row zero contains the low bits. -/
def word2 {n : ℕ} (bits : Fin 2 → Fin n → Bool) (j : Fin n) : BitVec 2 :=
  BitVec.ofBool (bits 1 j) ++ BitVec.ofBool (bits 0 j)

private def xorOnly : BuildM boolSignature (2 * 2 + 0) (List (List WireId)) := do
  let z ← Bit.const false
  let lo ← Bit.xor (shareId 2 0 0) (shareId 2 0 1)
  let hi ← Bit.xor (shareId 2 1 0) (shareId 2 1 1)
  pure [[lo, z], [hi, z]]

private abbrev linearB2A := MaskedCircuit.build 2 2 2 2 0 xorOnly

example : MaskedCircuit.buildOk 2 2 2 2 0 xorOnly = true := by rfl
example : linearB2A.andCount = 0 := by rfl

#guard decide (∀ x r, let y := (linearB2A.toGadget boolInterp).output x r
  word2 y 0 + word2 y 1 = word2 x 0 ^^^ word2 x 1)

private def identityBits : BuildM boolSignature (2 * 1 + 0) (List (List WireId)) :=
  pure [[shareId 1 0 0], [shareId 1 1 0]]

private abbrev oneShare := MaskedCircuit.build 2 1 1 2 0 identityBits

example : MaskedCircuit.buildOk 2 1 1 2 0 identityBits = true := by rfl
example : oneShare.size = 0 := by rfl
example : oneShare.andCount = 0 := by rfl

#guard decide (∀ x r, word2 ((oneShare.toGadget boolInterp).output x r) 0 = word2 x 0)

private def constantZero : BuildM boolSignature (2 * 0 + 0) (List (List WireId)) := do
  let z ← Bit.const false
  pure [[z]]

private abbrev noShares := MaskedCircuit.build 2 0 1 1 0 constantZero

example : MaskedCircuit.buildOk 2 0 1 1 0 constantZero = true := by rfl
example : noShares.andCount = 0 := by rfl

#guard decide (Implements (noShares.toGadget boolInterp) (boolEncoding 0) (boolEncoding 1)
  (fun s _ => s 0 && s 1))

example : ¬ IsXorAffine (fun x : BitVec 2 =>
    BitVec.ofBool (x.getLsbD 0 && x.getLsbD 1)) := by decide

end MaskingTest.Review.X2
