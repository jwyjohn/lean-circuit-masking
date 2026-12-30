/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.PairStage
import MaskingTest.Explore.PINIMixed.Robust

/-! Check both sender permutations and the carry correction. -/
namespace MaskingTest.PINIMixed.PairMessages

private def a (x r : BitVec 2) := r ^^^ ((x &&& r) <<< 1)
private def b (x r : BitVec 2) := x ^^^ r

#guard decide (∀ x r, a x (a x r) = r ∧ b x (b x r) = r)
#guard decide (∀ x y r, a x (b y r) ^^^ b y (a x r) = (x &&& y) <<< 1)
#guard decide (∀ x y r, (x ^^^ (a x (b y r) &&& 2)) + (y ^^^ (b y (a x r) &&& 2)) = x ^^^ y)

open Masking Masking.PINIMixed
#guard Robust.robustOne (regInterp (wordInterp 2)) (pairTwo 0)
#guard decide (Implements ((pairTwo 1).toGadget (regInterp (wordInterp 2)))
  (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) (fun s => s))
#guard decide (Implements ((pairTwo 1).toGadget (regInterp (wordInterp 2)))
  (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) (fun s => s))

end MaskingTest.PINIMixed.PairMessages
