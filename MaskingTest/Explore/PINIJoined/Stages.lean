/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisteredCosts
import Masking.Explore.PINIMixed.BitRegisters
import Masking.Explore.PINIMixed.RobustRecB2A
import Masking.Explore.PINIJoined.GeneralWidths

namespace Masking.PINIJoined
open PINIMixed Pipeline Prefix

private def checkPath (n k : ℕ) (b a : RegisteredConversion n k) : Bool :=
  let c := robustKsAdd n k
  decide (c.size < 2*b.size+n+a.size ↔ 0 < n) &&
    decide (c.regCount < 2*b.regCount+a.regCount ↔ 0 < n) &&
    decide (c.randCount < 2*b.randCount+a.randCount ↔ 2 ≤ n)

#guard [0,1,2,3].all fun n => [0,1,2,4,8].all fun k =>
  checkPath n k (robustRecB2A n k) (robustRecA2B n k) &&
  checkPath n k (robustKsB2A n k) (robustKsA2B n k)

#guard (List.range 101).all fun k =>
  let j := ksRounds k
  let g := if k ≤ 1 then 30 else 27*k+18
  let r := if k ≤ 1 then 8 else 9*k+2
  let w := if k ≤ 1 then 2 else 6
  let d := if k ≤ 1 then 3 else 2*k+2
  decide (70*j+8 < g ↔ k = 3 ∨ k = 5 ∨ k = 8 ∨ k = 9 ∨ 11 ≤ k) &&
    decide (36*j+4 < r ↔ k = 17 ∨ 21 ≤ k) &&
    decide (2*j < w ↔ 2 ≤ k ∧ k ≤ 5) && decide (2*j+2 < d ↔ 2 ≤ k)

end Masking.PINIJoined

namespace Masking.PINIJoined
open PINIMixed Pipeline Prefix PINIConv Direct

private def compareCells (n k : ℕ) : Bool :=
  let j := ksRounds k
  let q := n*(n-1)/2
  let l := min n (2^Nat.clog 2 n-n)
  let e := n*Nat.clog 2 n+(n-1)*(Nat.clog 2 n+1)
  let a := 36*j*pairCount n+17*j*mass n+l*(2*j+2)
  let g := 36*j*q+(17*j+4)*n
  (robustKsAdd n k).size == g &&
    (robustRecA2B n k).size == a &&
    (robustRecB2A n k).size == a+g+n+n^2+4*(n-1)+e*(2*j+2) &&
    (robustRecB2A n k).randCount == 2*j*(pairCount n+q)+q+(n-1) &&
    (piniRecB2A n k).size == 14*j*(pairCount (n-1)+q)+(5*j+2)*(mass (n-1)+n)+
      (n-1-1)+1+2*(n-1+(q-3))

#guard [2,3,4,5].all fun n => [0,2,3,8,10].all fun k => compareCells n k

end Masking.PINIJoined
