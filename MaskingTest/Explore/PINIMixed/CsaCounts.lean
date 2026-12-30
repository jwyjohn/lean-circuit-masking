/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustCsaA2B

/-! Read all three actual counts. Use the proved depth formula for wide programs. -/

namespace MaskingTest.PINIMixed.CsaCounts
open Masking Masking.PINIMixed

private def readCounts (n k : ℕ) :=
  let c := robustCsaA2B n k
  (c.size,c.regCount,c.randCount)

#eval [32,64].flatMap fun k => [2,3,4,8].map fun n => (n,k,readCounts n k,csaDepth n k)
#guard (List.range 10).all fun n =>
  readCounts n 4 == (csaGates n 4,csaRegs n 4,csaWords n 4)

#guard (List.range 5).all fun n =>
  let c := robustCsaA2B n 2
  c.depth regCost == csaDepth n 2

#guard [3,4,5,6,7,8].all fun n =>
  let c := robustCsaA2B n 5
  let x : Fin 1 → Fin n → BitVec 5 := fun _ j => BitVec.ofNat 5 (j.val*9 + 27)
  let y := (c.toGadget (regInterp (wordInterp 5))).output x
    (fun j => BitVec.ofNat 5 (7*j.val + 13)) 0
  xorSum y == ∑ j, x 0 j

end MaskingTest.PINIMixed.CsaCounts
