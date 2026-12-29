/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustPrefix
import Masking.Explore.PINIMixed.RegisteredAdder

/-! Counts of the compiled register programs and small additions. -/

namespace MaskingTest.Explore.PINIMixed

open Masking Masking.PINIMixed

#guard decide (Implements ((robustKsAdd 2 1).toGadget (regInterp (wordInterp 1)))
  (xorEncoding 2 1) (xorEncoding 2 1) (fun s _ => s 0 + s 1))
#guard (List.range 10).all fun k =>
  let c := robustKsAdd 2 k
  let j := ksRounds k
  (c.size,c.regCount,c.randCount,c.depth regCost) == (70*j+8,36*j+4,2*j,2*j+2)
#guard (robustKsAdd 0 2).depth regCost == 0
#guard (robustKsAdd 3 2).depth regCost == 4
#guard (robustKsAdd 2 2).size > (registeredAdderCost 2).1
#guard (robustKsAdd 2 32).depth regCost < 2 * 32 + 1
#guard ∀ x : Fin 3 → BitVec 2, (x 0 + x 1) + x 2 = ∑ i, x i

end MaskingTest.Explore.PINIMixed
