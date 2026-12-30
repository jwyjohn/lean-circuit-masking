/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecA2B
import MaskingTest.Explore.PINIMixed.Robust

/-! Exhaustive small inputs, actual cones and balanced and unbalanced trees. -/

namespace MaskingTest.PINIMixed.RobustRecA2B
open Masking Masking.PINIMixed

#guard decide (Implements ((robustRecA2B 2 2).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 2)) (robustRecA2B 2 2)
#guard decide (Implements ((robustRecA2B 3 1).toGadget (regInterp (wordInterp 1)))
  (addEncoding 3 (BitVec 1)) (xorEncoding 3 1) (fun s => s))
#guard (List.range 6).all fun n =>
  let c := robustRecA2B n 3
  let b := robustKsA2B n 3
  (c.size,c.regCount,c.randCount,c.depth regCost) ==
    (intervalGates n 3,intervalRegs n 3,intervalWords n 3,treeDepth n 3) &&
    (c.size < b.size) == decide (2 ≤ n) &&
    (c.regCount < b.regCount) == decide (2 ≤ n) &&
    (c.randCount < b.randCount) == decide (3 ≤ n)

#guard
  let c := robustRecA2B 5 5
  let x : Fin 1 → Fin 5 → BitVec 5 := fun _ => ![17,21,11,2,23]
  xorSum ((c.toGadget (regInterp (wordInterp 5))).output x
    (fun j => BitVec.ofNat 5 (j.val * 5 + 2)) 0) == 10

end MaskingTest.PINIMixed.RobustRecA2B
