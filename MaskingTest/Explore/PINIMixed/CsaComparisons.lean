/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarryMaskComparison

/-! Strict savings at small share counts and widths. -/

namespace MaskingTest.PINIMixed.CsaComparisons
open Masking Masking.PINIMixed
open Pipeline CSA PINIConv.Direct
open PINIConv.Rec (treeSum)

private def win (a b c k : ℕ) : Bool := by
  exact @decide (wins a b c k) (by unfold wins; infer_instance)

private def checkA (n k : ℕ) :=
  let u := 2*shortCount n
  let d := decide (3 ≤ n ∧ (4 ≤ k ∨ n ≤ 3*2^(Nat.clog 2 n-2)))
  (csaGates n k < intervalGates n k) ==
      win (treeSum gateStep n + 4*n) u (children (Merge.gates 1) n + u) k &&
    (csaRegs n k < intervalRegs n k) ==
      win (treeSum regStep n + 2*n) u (children (Merge.regs 1) n + u) k &&
    (csaWords n k < intervalWords n k) ==
      win (treeSum wordStep n) 0 (children (Merge.words 1) n) k &&
    (csaDepth n k < treeDepth n k) == d &&
    (csaGates n k < treeGates n k) == decide (3 ≤ n) &&
    (csaRegs n k < treeRegs n k) == decide (3 ≤ n) &&
    (csaWords n k < treeWords n k) == decide (3 ≤ n)

private def checkB (n k : ℕ) :=
  let u := maskWait n
  let v := (n-1)*(levels n+2)
  (csaMaskGates n k < intervalMaskGates n k) ==
      (n == 1 || 2 ≤ n && win (treeSum gateStep n + extraG n + v) u
        (36*pairCount n + 17*mass n + u) k) &&
    (csaMaskRegs n k < intervalMaskRegs n k) ==
      (n == 1 || 2 ≤ n && win (treeSum regStep n + extraR n + v) u
        (16*pairCount n + 10*mass n + u) k) &&
    (csaMaskWords n k < intervalMaskWords n k) ==
      (2 ≤ n && win (treeSum wordStep n + Product.pairs n) 0 (2*pairCount n) k) &&
    (csaMaskDepth n k < (if n = 0 then 0 else maskDepth n k)) == decide (1 ≤ n) &&
    (csaMaskGates n k < maskGates n k) == decide (1 ≤ n) &&
    (csaMaskRegs n k < maskRegs n k) == decide (1 ≤ n) &&
    (csaMaskWords n k < maskWords n k) == decide (2 ≤ n)

#guard [0,1,2,3,4,5,6,9,10,17,18,32,64].all fun k =>
  (List.range 24).all fun n => checkA n k && checkB n k

#guard (intervalGates 3 2,intervalRegs 3 2,intervalWords 3 2,treeDepth 3 2) == (233,118,8,8)
#guard (csaGates 3 2,csaRegs 3 2,csaWords 3 2,csaDepth 3 2) == (276,129,9,6)

end MaskingTest.PINIMixed.CsaComparisons
