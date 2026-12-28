/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Three Boolean shares

The two programs use the standard input layout. Each security check includes all wires
of the program and the constant wire of `toGadget`.
-/

namespace MaskingTest.Review.X2

open Masking

private def twoMasks : BuildM boolSignature (1 * 3 + 2) (List (List WireId)) := do
  let u ← freshRand (randId 1 3 0)
  let v ← freshRand (randId 1 3 0)
  let w ← Bit.xor u v
  let a ← Bit.xor (shareId 3 0 0) u
  let b ← Bit.xor (shareId 3 0 1) v
  let c ← Bit.xor (shareId 3 0 2) w
  pure [[a, b, c]]

private abbrev orderTwo := (MaskedCircuit.build 1 3 3 1 2 twoMasks).toGadget boolInterp

example : MaskedCircuit.buildOk 1 3 3 1 2 twoMasks = true := by rfl

#guard decide (Implements orderTwo (boolEncoding 3) (boolEncoding 3) id)
#guard decide (IsSNI orderTwo 2)
#guard decide (∀ x, ∀ T : Finset (Fin 3), T.card = 2 →
  IsUniform (fun r => T.restrict (orderTwo.output x r 0)))

private def oneMask : BuildM boolSignature (1 * 3 + 1) (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let z ← Bit.const false
  let a ← Bit.xor (shareId 3 0 0) r
  let b ← Bit.xor a (shareId 3 0 1)
  let c ← Bit.xor b (shareId 3 0 2)
  pure [[z, r, c]]

private abbrev orderOne := (MaskedCircuit.build 1 3 3 1 1 oneMask).toGadget boolInterp

example : MaskedCircuit.buildOk 1 3 3 1 1 oneMask = true := by rfl

#guard decide (Implements orderOne (boolEncoding 3) (boolEncoding 3) id)
#guard decide (IsSNI orderOne 1)
#guard decide (∀ x, ¬ IsUniform (fun r =>
  (orderOne.output x r 0 0, orderOne.output x r 0 1)))

end MaskingTest.Review.X2
