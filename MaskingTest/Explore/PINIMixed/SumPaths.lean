/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumPathCosts
import Masking.Explore.PINIMixed.ArithmeticTotal

/-! Arithmetic input stages and path depth comparisons. -/

namespace MaskingTest.PINIMixed.SumPaths
open Masking Masking.PINIMixed Pipeline SumRows

#guard [1,2,3,4].all fun n => (List.range 6).all fun m =>
  let c := robustArithmeticSum n 4 m
  let x : Fin (m+1) → Fin n → BitVec 4 := fun i j => BitVec.ofNat 4 (3*i.val+7*j.val+5)
  let y := (c.toGadget (regInterp (wordInterp 4))).output x
    (fun j => BitVec.ofNat 4 (j.val+9)) 0
  c.size == m*n+csaGates n 4 && c.regCount == csaRegs n 4 && c.randCount == csaWords n 4 &&
    xorSum y == ∑ i, ∑ j, x i j

#guard [0,1,2].all fun m =>
  let c := robustArithmeticSum 2 2 m
  c.depth regCost == csaDepth 2 2

#guard (List.range 6).all fun n => [0,1,2,3,4,5,32].all fun k =>
  (List.range 150).all fun m =>
    let c := sumDepth n k m
    let p := if n = 0 then 0 else maskDepth n k + treeDepth n k
    (c < p) == decide (0 < n ∧ CSA.levels (m+1) ≤ 2*treeDepth n k) &&
      (p < c) == decide (0 < n ∧ 2*treeDepth n k < CSA.levels (m+1))

end MaskingTest.PINIMixed.SumPaths
