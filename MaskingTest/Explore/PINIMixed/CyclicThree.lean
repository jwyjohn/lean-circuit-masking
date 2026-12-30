/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CyclicThree

/-! Check all inputs and tapes for the cyclic carry identity. -/

namespace MaskingTest.PINIMixed.CyclicThree
open Masking Masking.PINIMixed

private def row (x r : Fin 3 → BitVec 2) (i : Fin 3) :=
  let a := x (i+1) ^^^ r (i+1)
  x i ^^^ (((x i &&& a) ^^^ (r (i+2) &&& (r i ^^^ a))) <<< 1)

#guard ∀ x r : Fin 3 → BitVec 2,
  xorSum (row x r) = ∑ i, x i ∧ (∑ i, row x r i) = xorSum x

#guard (cyclicThree.size,cyclicThree.regCount,cyclicThree.randCount,cyclicThree.depth regCost)
  == (24,3,3,1)
#guard ∀ x r : Fin 3 → BitVec 2,
  (RegisterCover.gadget cyclicThree).output (fun _ => x) r 0 = row x r

example : IsRobustPINI (RegisterCover.gadget cyclicThree) cyclicThree.glitchExt 1 :=
  cyclicThree_isRobustPINI

end MaskingTest.PINIMixed.CyclicThree
