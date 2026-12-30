/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.JointThree

/-! Check the two permutations on a three-bit tape before compiling the circuit. -/
namespace MaskingTest.PINIMixed.ThreeMessages

private def a (x r : BitVec 3) :=
  (r ^^^ ((x &&& r &&& 2) <<< 1)) - ((x &&& r &&& 1) <<< 1)

private def b (y r : BitVec 3) :=
  (r ^^^ (y &&& 1) ^^^ (((y <<< 1) &&& r &&& 2) <<< 1)) + (y &&& 2)

#guard ∀ x r s, (a x r = a x s → r = s) ∧ (b x r = b x s → r = s)
#guard ∀ x y r, x + (a x (b y r) &&& 6) + (y - (b y (a x r) &&& 6)) = x ^^^ y

open Masking Masking.PINIMixed
#guard ∀ x r, a x r = Pipeline.Table.Three.alpha x r ∧ b x r = Pipeline.Table.Three.beta x r
#guard decide (Implements (jointThreeB2A.toGadget (regInterp (wordInterp 3)))
  (xorEncoding 2 3) (addEncoding 2 (BitVec 3)) (fun s => s))
#guard (jointThreeB2A.size,jointThreeB2A.regCount,jointThreeB2A.randCount,
  jointThreeB2A.depth regCost) == (34,2,1,1)

private def wider (k : ℕ) :=
  let a := fun x r : BitVec k => r - ((x &&& r) <<< 1)
  let b := fun y r : BitVec k => (r ^^^ (y &&& 1) ^^^ ((y <<< 2) &&& (r <<< 1))) + (y &&& 2)
  a 4 (b 4 0) == b 4 (a 4 0) && (4 : BitVec k) + 4 != 0

#guard [4,5,6,7,8,16,32,64].all wider

end MaskingTest.PINIMixed.ThreeMessages
