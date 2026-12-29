/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Security.MixedPINI.Wires

/-!
# Compiled checks of the even masks and the observable wires
-/

namespace Masking.PINIJoined

open PINIConv PINILimits MaskingTest

#guard (List.range 6).all fun k =>
  decide (IsUniform (shiftMask (k := k)))

#guard decide (∀ a b r : BitVec 2,
  Word.valAt (evenB2ABody 2).run'.2 (triple a b r) 3 = r <<< 1 ∧
  Word.valAt (evenA2BBody 2).run'.2 (triple a b r) 3 = r <<< 1)

#guard decide (∀ a b r s : BitVec 2, r <<< 1 = s <<< 1 →
  ∀ i : Fin 25, i.val ≠ 2 →
    Word.valAt (evenB2AState 2) (triple a b r) i =
    Word.valAt (evenB2AState 2) (triple a b s) i)

#guard pini1 (reducedB2A 2)
#guard decide (Implements (reducedB2A 2) (xorEncoding 2 2)
  (addEncoding 2 (BitVec 2)) fun s => s)

#guard pini1 (reducedA2B 2)
#guard decide (Implements (reducedA2B 2) (addEncoding 2 (BitVec 2))
  (xorEncoding 2 2) fun s => s)

#guard (List.range 5).all fun k =>
  let c := evenA2B k
  MaskedCircuit.buildOk 1 2 2 1 1 (evenA2BBody k) && c.size == 14 + 6 * (k - 1) &&
    fastIsPINI c 1 && decide (Implements (c.toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)

end Masking.PINIJoined
