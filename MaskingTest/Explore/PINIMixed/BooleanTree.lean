/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.BooleanTree
import MaskingTest.Explore.PINIMixed.Robust

/-! Tests of the actual register circuit including the final refresh. -/

namespace MaskingTest.PINIMixed.BooleanTree

open Masking Masking.PINIMixed

#guard decide (Implements ((robustKsB2A 2 1).toGadget (regInterp (wordInterp 1)))
  (xorEncoding 2 1) (addEncoding 2 (BitVec 1)) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 1)) (robustKsB2A 2 1)
#guard (List.range 5).all fun n =>
  let c := robustKsB2A n 3
  (c.size,c.regCount,c.randCount,c.depth regCost) ==
    (maskGates n 3,maskRegs n 3,maskWords n 3,if n = 0 then 0 else maskDepth n 3)

#guard
  let c := robustKsB2A 3 4
  let x : Fin 1 → Fin 3 → BitVec 4 := fun _ => ![11,7,4]
  let y := (c.toGadget (regInterp (wordInterp 4))).output x
    (fun i => BitVec.ofNat 4 (i.val*5+9)) 0
  y 0 + y 1 + y 2 == xorSum (x 0) && y 1 == -9 && y 2 == -14

end MaskingTest.PINIMixed.BooleanTree
