/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A
import MaskingTest.Explore.PINIMixed.Robust

/-! Check both blocks of the masked sum with the new interval conversion. -/

namespace MaskingTest.PINIMixed.RobustRecB2A
open Masking Masking.PINIMixed

#guard decide (Implements ((robustRecB2A 2 1).toGadget (regInterp (wordInterp 1)))
  (xorEncoding 2 1) (addEncoding 2 (BitVec 1)) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 1)) (robustRecB2A 2 1)
#guard (List.range 5).all fun n =>
  let c := robustRecB2A n 3
  let b := robustKsB2A n 3
  (c.size,c.regCount,c.randCount) ==
    (intervalMaskGates n 3,intervalMaskRegs n 3,intervalMaskWords n 3) &&
    (n > 2 || c.depth regCost == (if n = 0 then 0 else maskDepth n 3)) &&
    (c.size < b.size) == decide (2 ≤ n) &&
    (c.regCount < b.regCount) == decide (2 ≤ n) &&
    (c.randCount < b.randCount) == decide (3 ≤ n)

#guard
  let c := robustRecB2A 3 4
  let x : Fin 1 → Fin 3 → BitVec 4 := fun _ => ![11,7,4]
  let y := (c.toGadget (regInterp (wordInterp 4))).output x
    (fun i => BitVec.ofNat 4 (i.val*5+9)) 0
  y 0 + y 1 + y 2 == xorSum (x 0) && y 1 == -9 && y 2 == -14

end MaskingTest.PINIMixed.RobustRecB2A
