/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumBaselines

/-! Read counts from both prefix reference programs. -/

namespace MaskingTest.PINIMixed.SumBaselines
open Masking Masking.PINIMixed PINIJoined Pipeline SumRows

private def counts {n k m : ℕ} (c : RegisteredTotal n k m) :=
  (c.size,c.regCount,c.randCount)

private def matchesBudget {n k m : ℕ} (c : RegisteredTotal n k m) (p : Budget) :=
  counts c == (p.gates,p.regs,p.words)

#guard [0,1,2].all fun n => (List.range 3).all fun m =>
  let a := robustKsChain n 2 m
  let b := robustKsBalanced n 2 m
  matchesBudget a (chain n 2 m) && matchesBudget b (balanced n 2 m) &&
    a.depth regCost == (chain n 2 m).stages && b.depth regCost == (balanced n 2 m).stages

#guard [2,3,4].all fun n => [1,2,3,4,5,6].all fun m =>
  [robustKsChain n 4 m,robustKsBalanced n 4 m].all fun c =>
    let x : Fin (m+1) → Fin n → BitVec 4 := fun i j => BitVec.ofNat 4 (i.val+3*j.val+1)
    let y := (c.toGadget (regInterp (wordInterp 4))).output x
      (fun j => BitVec.ofNat 4 (5*j.val+7)) 0
    xorSum y == ∑ i, xorSum (x i)

#guard [2,3,4].all fun n => [1,3].all fun m =>
  matchesBudget (robustKsChain n 32 m) (chain n 32 m) &&
    matchesBudget (robustKsBalanced n 32 m) (balanced n 32 m)

private def fields (p : Budget) := (p.gates,p.regs,p.words,p.stages)

#eval [2,3,4].flatMap fun n => [1,3,7,15].map fun m =>
  (n,m+1,fields (chain n 32 m),fields (balanced n 32 m))

end MaskingTest.PINIMixed.SumBaselines
