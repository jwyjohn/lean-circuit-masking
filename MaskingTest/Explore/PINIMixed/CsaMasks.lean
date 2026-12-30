/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustCsaB2A

/-! Actual mask conversion counts, small depths and nonconstant tapes. -/

namespace MaskingTest.PINIMixed.CsaMasks
open Masking Masking.PINIMixed

private def readCounts (n k : ℕ) :=
  let c := robustCsaB2A n k
  (c.size,c.regCount,c.randCount)

#eval [32,64].flatMap fun k => [2,3,4,8].map fun n => (n,k,readCounts n k,csaMaskDepth n k)
#guard (List.range 9).all fun n =>
  readCounts n 4 == (csaMaskGates n 4,csaMaskRegs n 4,csaMaskWords n 4)

#guard (List.range 4).all fun n =>
  let c := robustCsaB2A n 2
  c.depth regCost == csaMaskDepth n 2

#guard (List.range 7).all fun n =>
  let c := robustCsaB2A n 5
  let x : Fin 1 → Fin n → BitVec 5 := fun _ j => BitVec.ofNat 5 (j.val*9 + 27)
  let y := (c.toGadget (regInterp (wordInterp 5))).output x
    (fun j => BitVec.ofNat 5 (7*j.val + 13)) 0
  (∑ j, y j) == xorSum (x 0)

end MaskingTest.PINIMixed.CsaMasks
