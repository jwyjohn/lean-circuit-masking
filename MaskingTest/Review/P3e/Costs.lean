/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarryMaskComparison

/-! Program depths at small sizes and exact comparisons for two shares. -/

namespace MaskingTest.Review.P3e
open Masking Masking.PINIMixed Pipeline CSA
open PINIConv.Rec (treeSum_split treeSum_leaf)

#guard [0,1,2].all fun n => [0,1,2,3].all fun k =>
  (robustCsaA2B n k).depth regCost == csaDepth n k &&
  (robustCsaB2A n k).depth regCost == csaMaskDepth n k &&
  (compress n k).stage.circuit.depth regCost == (if n == 0 then 0 else 2)

#guard [0,1,2,3,4,5,6,7,8,9,10,17,18,32].all fun k =>
  (csaGates 4 k < intervalGates 4 k) == decide (6 ≤ k) &&
  (csaRegs 4 k < intervalRegs 4 k) == decide (6 ≤ k) &&
  (csaWords 4 k < intervalWords 4 k) == decide (10 ≤ k) &&
  (csaDepth 4 k < treeDepth 4 k) == decide (4 ≤ k) &&
  (csaMaskGates 4 k < intervalMaskGates 4 k) == decide (4 ≤ k) &&
  (csaMaskRegs 4 k < intervalMaskRegs 4 k) == decide (4 ≤ k) &&
  (csaMaskWords 4 k < intervalMaskWords 4 k) == decide (4 ≤ k)

example (n k : ℕ) :
    (compress n k).stage.circuit.depth regCost = if n = 0 then 0 else 2 :=
  ((compress n k).cost (by decide) (by rintro rfl; rfl)).2.2.2

/-- At two shares the two A2B trees agree on tape and depth at every width. -/
theorem two_shares (k : ℕ) :
    let a := robustCsaA2B 2 k
    let b := robustRecA2B 2 k
    a.size = b.size + 10 ∧ a.regCount = b.regCount + 4 ∧
      a.randCount = b.randCount ∧ a.depth regCost = b.depth regCost := by
  obtain ⟨g,r,w,d⟩ := robustCsaA2B_cost 2 k
  obtain ⟨G,R,W,D⟩ := robustRecA2B_cost 2 k
  dsimp only
  rw [g,r,w,d,G,R,W,D]
  have h := separate 2 k le_rfl
  norm_num [csaGates,csaRegs,csaWords,csaDepth,treeDepth,levels,
    treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2),
    gateStep,regStep,wordStep,children,shortCount,
    show Nat.clog 2 2 = 1 by decide,show Nat.clog 2 1 = 0 by decide] at h ⊢
  omega

example :
    let a := robustCsaA2B 2 8
    let b := robustRecA2B 2 8
    (a.size,a.regCount,a.randCount,a.depth regCost) = (220,112,6,8) ∧
    (b.size,b.regCount,b.randCount,b.depth regCost) = (210,108,6,8) := by
  obtain ⟨g,r,w,d⟩ := two_shares 8
  obtain ⟨G,R,W,D⟩ := robustRecA2B_pow 1 8
  dsimp only
  rw [show 2^1 = 2 from rfl] at G R W D
  rw [g,r,w,d,G,R,W,D]
  decide

end MaskingTest.Review.P3e
