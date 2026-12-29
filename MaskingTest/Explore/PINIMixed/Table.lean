/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.Latency
import MaskingTest.Explore.PINIMixed.Robust

/-! Check the table identities on small words. -/

namespace MaskingTest.PINIMixed.Table

open Masking Masking.PINIMixed

#guard ∀ x y : BitVec 4,
  let z := x ^^^ y
  ((z ||| -z) >>> 3) - 1 = if x = y then -1 else 0
#guard ∀ x y r : BitVec 2,
  xorSum (fun j : Fin 4 => if x = BitVec.ofFin j then (BitVec.ofFin j + y) ^^^ r else 0)
    = (x+y) ^^^ r
#guard ∀ x y r s : BitVec 2,
  let j := y ^^^ r
  ((x ^^^ (j ^^^ r)) - s) + s = x ^^^ y ∧ ((x + (j ^^^ r)) ^^^ s) ^^^ s = x+y

#guard decide (Implements ((oneRandRobustA2B 2).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 2)) (oneRandRobustA2B 2)
#guard (List.range 5).all fun k =>
  let c := oneRandRobustA2B k
  (c.size,c.regCount,c.randCount,latency c) == (14*2^k+2,2*2^k+3,1,2)

#guard (List.range 5).all fun k =>
  [singleStageA2B k,singleStageB2A k].all fun c =>
    (c.size,c.regCount,c.randCount,latency c) == (23*2^k,1+2^k,2^k+1,1)
#guard Robust.robustOne (regInterp (wordInterp 1)) (singleStageA2B 1)
#guard Robust.robustOne (regInterp (wordInterp 1)) (singleStageB2A 1)
#guard decide (Implements ((singleStageA2B 2).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard decide (Implements ((singleStageB2A 2).toGadget (regInterp (wordInterp 2)))
  (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s))

end MaskingTest.PINIMixed.Table
