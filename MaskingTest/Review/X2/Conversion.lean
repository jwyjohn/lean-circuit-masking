/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Review.X2.Arithmetic

/-!
# Two-bit conversion with two shares

Each bit position is a separate input sharing. The program has no random inputs.
Arithmetic decoding packs two bit positions and adds the two words modulo four.
-/

namespace MaskingTest.Review.X2

open Masking

private def conversionBody : BuildM boolSignature (2 * 2 + 0) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 1 0
  let c := shareId 2 0 1
  let d := shareId 2 1 1
  let v ← Bit.xor c b
  let u ← Bit.and a v
  let na ← Bit.not a
  let w ← Bit.and na b
  let hi ← Bit.xor u w
  pure [[a, c], [hi, d]]

private abbrev conversion := MaskedCircuit.build 2 2 2 2 0 conversionBody

example : MaskedCircuit.buildOk 2 2 2 2 0 conversionBody = true := by rfl
example : conversion.size = 5 := by rfl
example : conversion.andCount = 2 := by rfl
example : conversion.randCount = 0 := by rfl

example : ∀ a b c : Bool, ((a && (c ^^ b)) ^^ (!a && b)) = (b ^^ (a && c)) := by
  decide

#guard decide (∀ x r, let y := (conversion.toGadget boolInterp).output x r
  (addEncoding 2 (BitVec 2)).decode (word2 y) = (xorEncoding 2 2).decode (word2 x))

#guard decide (IsProbingSecure (conversion.toGadget boolInterp) (boolEncoding 2) 1)

end MaskingTest.Review.X2
