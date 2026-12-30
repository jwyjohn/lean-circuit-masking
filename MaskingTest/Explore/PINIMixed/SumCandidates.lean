/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarryBounds

/-! Small instances of the proposed reduction and register bounds. -/

namespace MaskingTest.PINIMixed.SumCandidates
open Masking Masking.PINIMixed Pipeline Prefix

private def delayRows (p : ℕ) : ℕ :=
  if h : 4 ≤ p then
    delayRows (p/2) + delayRows (p-p/2) + 2*(CSA.levels (p-p/2)-CSA.levels (p/2)) + 2
  else 0
termination_by p
decreasing_by all_goals omega

#guard (List.range 100).all fun p => delayRows p ≤ 3*(p-2)

#guard (List.range 100).all fun m =>
  (List.range m).sum == m*(m-1)/2 &&
    (m+1)*(m+1-1)/2 == m*(m-1)/2+m &&
    (2^Nat.clog 2 (m+1) - (m+1)) ≤ m+1

#guard [0,1,2,3,4,5,8,32].all fun k => (List.range 8).all fun n =>
  (List.range 20).all fun m =>
    let d := n*delayRows (m+1)
    let g := (m-1)*(gates n+10*n)+d
    let r := (m-1)*(regs n+4*n)+d
    let w := (m-1)*Product.pairs n
    (g < (m-1)*addGates n k) == decide (0 < n ∧ 2 ≤ m) &&
      (r < (m-1)*addRegs n k) == decide (0 < n ∧ 2 ≤ m) &&
      (w < (m-1)*addWords n k) == decide (2 ≤ n ∧ 2 ≤ m) &&
      (csaDepth (m+1) k < m*addDepth k) == decide (2 ≤ m)

#guard (List.range 8).all fun x => (List.range 8).all fun y =>
  (List.range 8).all fun z => (List.range 8).all fun w =>
    let a := ![BitVec.ofNat 3 x,BitVec.ofNat 3 y,BitVec.ofNat 3 z,BitVec.ofNat 3 w]
    let b := CSA.reduceFour a
    b 0 + b 1 == ∑ j, a j

end MaskingTest.PINIMixed.SumCandidates
