/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.ErasedGates

/-! Compare the erased counts, including the first round and odd splits. -/

namespace MaskingTest.PINIMixed.ErasedCosts
open Masking Masking.PINIMixed Pipeline PINIConv Direct
open Rec (treeSum)

private def candidates (n : ℕ) :=
  let p := pairCount n
  let u := mass n
  let q := Product.pairs n
  let d := treeSum (fun i => if i = 3 then 1 else 0) n
  let g := treeSum CSA.gateStep n - treeSum CSA.regStep n
  let w := treeSum CSA.wordStep n
  let tri := 2*p-n-2*d
  let base := g+2*n
  let slope := 20*p+7*u-(20*q+7*n)
  g+27*n+29*d == 20*p+18*u && w == tri && 2*u ≤ g+n &&
    (14*p+5*u > 20*q+7*n) == decide (4 ≤ n) &&
    (base < 2*slope) == decide (n=3) && (base == 3*slope) == decide (n=4) &&
    (base < 3*slope) == decide (n=3 ∨ 5 ≤ n) &&
    (w < 2*(p-q)) == false &&
    (w < 4*(p-q)) == decide (n=3) &&
    (w < 6*(p-q)) == decide (n=3 ∨ 5 ≤ n) &&
    (w < 8*(p-q)) == decide (3 ≤ n) && w < 2*(3*p-2*q)

#guard (List.range 99).all fun m => candidates (m+2)

#eval [2,3,4,5,8,16].map fun n =>
  (n, [2,4,8,32].map fun k =>
    (csaGates n k-csaRegs n k,csaWords n k))

#guard (List.range 6).all fun n => [2,4,6,9,10].all fun k =>
  let a := erasedCsaA2B n k
  let b := pairRecA2B n k
  let h := decide ((n = 3 ∧ 4 ≤ k) ∨ (n = 4 ∧ 10 ≤ k) ∨ (5 ≤ n ∧ 6 ≤ k))
  (a.size,a.randCount) == (csaGates n k-csaRegs n k,csaWords n k) &&
    (a.size < b.size) == h && (a.randCount < b.randCount) == h

#guard decide (Implements ((erasedCsaA2B 2 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)

end MaskingTest.PINIMixed.ErasedCosts
