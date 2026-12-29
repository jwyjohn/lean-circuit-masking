/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.WordHPC
import Masking.Gadgets.KoggeStone.Carry

/-! Small word checks for the two registered parts of an HPC2 product. -/

namespace MaskingTest.Explore.PINIMixed

open Masking Masking.PINIMixed

#guard ∀ x y r : BitVec 2, (~~~x &&& r) ^^^ (x &&& (y ^^^ r)) = r ^^^ (x &&& y)
#guard ∀ x y z r : BitVec 2,
  let s := r ^^^ (x &&& (y ^^^ z))
  (~~~x &&& r) = (~~~x &&& s) ∧ (x &&& (y ^^^ r)) = (x &&& (z ^^^ s))

#guard decide (Implements ((hpc2Word 2 2).toGadget (regInterp (wordInterp 2)))
  (xorEncoding 2 2) (xorEncoding 2 2) (fun s _ => s 0 &&& s 1))
#guard decide (Implements ((hpc2Word 3 1).toGadget (regInterp (wordInterp 1)))
  (xorEncoding 3 1) (xorEncoding 3 1) (fun s _ => s 0 &&& s 1))
#guard ((hpc2Word 3 8).size, (hpc2Word 3 8).regCount, (hpc2Word 3 8).randCount,
  (hpc2Word 3 8).depth regCost) == (69,33,3,2)
#guard ∀ x y : BitVec 5, x ^^^ y ^^^ (ksG x y (ksRounds 5) <<< 1) = x + y

end MaskingTest.Explore.PINIMixed
