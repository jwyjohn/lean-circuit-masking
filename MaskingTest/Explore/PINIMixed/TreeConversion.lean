/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.TreeConversion
import MaskingTest.Explore.PINIMixed.Robust

/-! The registered tree and the masked recombination identities. -/

namespace MaskingTest.PINIMixed.TreeConversion

open Masking Masking.PINIMixed

#guard decide (Implements ((robustKsA2B 2 2).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 2)) (robustKsA2B 2 2)
#guard (List.range 6).all fun n =>
  let c := robustKsA2B n 3
  (c.size,c.regCount,c.randCount,c.depth regCost) ==
    (treeGates n 3,treeRegs n 3,treeWords n 3,treeDepth n 3)

#guard ∀ x y z a b c : BitVec 2,
  (x ^^^ a ^^^ b) ^^^ (y ^^^ a ^^^ c) ^^^ (z ^^^ b ^^^ c) = x ^^^ y ^^^ z
#guard ∀ x y a b : BitVec 2, ((x ^^^ y) + (a + b)) + (-a + -b) = x ^^^ y

end MaskingTest.PINIMixed.TreeConversion
