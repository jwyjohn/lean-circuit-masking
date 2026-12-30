/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustCsaSum

/-! Read the counts from the programs. Use the depth formula for the large cases. -/

namespace MaskingTest.PINIMixed.SumCircuits
open Masking Masking.PINIMixed Pipeline SumRows

private def counts (n k m : ℕ) :=
  let c := robustCsaSum n k m
  (c.size,c.regCount,c.randCount)

#eval [2,3,4].flatMap fun n => [1,3,7,15].map fun m =>
  (n,m+1,counts n 32 m,sumDepth n 32 m)

#guard [2,3,4].all fun n => [1,3,7,15].all fun m =>
  counts n 32 m == (sumGates n 32 m,sumRegs n 32 m,sumWords n 32 m)

#guard [0,1,2].all fun n => (List.range 6).all fun m =>
  let c := robustCsaSum n 2 m
  counts n 2 m == (sumGates n 2 m,sumRegs n 2 m,sumWords n 2 m) &&
    c.depth regCost == sumDepth n 2 m

#guard decide (Implements ((robustCsaSum 2 1 2).toGadget (regInterp (wordInterp 1)))
  (xorEncoding 2 1) (xorEncoding 2 1) (fun s _ => ∑ i, s i))

#guard [2,3,4].all fun n => (List.range 10).all fun m =>
  let c := robustCsaSum n 5 m
  let x : Fin (m+1) → Fin n → BitVec 5 := fun i j => BitVec.ofNat 5 (i.val*7+j.val*9+17)
  let y := (c.toGadget (regInterp (wordInterp 5))).output x
    (fun j => BitVec.ofNat 5 (3*j.val+11)) 0
  xorSum y == ∑ i, xorSum (x i)

end MaskingTest.PINIMixed.SumCircuits
