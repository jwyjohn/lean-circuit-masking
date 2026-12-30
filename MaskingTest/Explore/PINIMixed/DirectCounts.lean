/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A
import Masking.Explore.PINIConv.DirectB2ACost
import Masking.Explore.PINIConv.SparseA2B

/-! Compare actual programs on both sides of the gate and word thresholds. -/

namespace MaskingTest.PINIMixed.DirectCounts
open Masking Masking.PINIMixed Masking.PINIConv Direct

private def check (n k : ℕ) : Bool :=
  let a := robustRecA2B n k
  let b := robustRecB2A n k
  let x := piniRecA2B n k
  let y := piniRecB2A n k
  let s := sparseRecA2B n k
  let j := ksRounds k
  let p := n*(n-1)/2
  let h := Nat.clog 2 n
  let u := min n (2^h-n)
  let v := u+n*h+(n-1)*(h+1)
  a.size == 36*j*pairCount n + 17*j*mass n + (2*j+2)*u &&
  b.size == 36*j*(pairCount n+p) + 17*j*(mass n+n) + (2*j+2)*v + 5*n+4*(n-1)+n^2 &&
  (x.size + a.regCount < a.size) == decide (2 ≤ n) &&
  (s.size + a.regCount < a.size) == decide (2 ≤ n) &&
  (y.size + b.regCount < b.size) == decide (1 ≤ n) &&
  3*a.randCount == 2*x.randCount && x.randCount == s.randCount &&
  (b.randCount < y.randCount) == decide (5 ≤ n ∨ n = 4 ∧ 4 ≤ k) &&
  (y.randCount < b.randCount) == decide (n = 2 ∨ n = 3 ∨ n = 4 ∧ k ≤ 3)

#guard (List.range 7).all fun n => [0,2,3,4,6].all fun k => check n k

end MaskingTest.PINIMixed.DirectCounts
