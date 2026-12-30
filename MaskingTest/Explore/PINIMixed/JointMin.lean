/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.JointMin
import MaskingTest.Explore.PINIMixed.Robust

/-! Evaluate both decoders and the actual extended probes on the same program. -/

namespace MaskingTest.PINIMixed.JointMin
open Masking Masking.PINIMixed

#guard (jointTwo.size, jointTwo.regCount, jointTwo.randCount, latency jointTwo) == (15,2,1,1)
#guard Robust.robustOne (regInterp (wordInterp 2)) jointTwo
#guard decide (Implements (jointTwo.toGadget (regInterp (wordInterp 2)))
  (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s))
#guard decide (Implements (jointTwo.toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))

end MaskingTest.PINIMixed.JointMin
