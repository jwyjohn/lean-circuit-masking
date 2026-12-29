/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectB2ACost
import Masking.Explore.PINIConv.SparseA2B
import Masking.Explore.PINIConv.Table
import Masking.Explore.PINIJoined.BestPaths
import Masking.Explore.PINILimits.Gates

/-!
# Checking the candidates for the two cost minima
-/

namespace Masking.PINIConv

#eval (fastIsSNI (a2bTwoBit.circuit 2) 1, fastIsSNI (PINILimits.b2aTwoBit.circuit 2) 1)

#guard (List.range 24).all fun d =>
  let n := d + 1
  3 * bczGates n + 15 * n + 26 == 22 * 2 ^ n + (if n % 2 = 0 then 1 else 0)

private def minimum {n k : ℕ} (x : Rec.Circuit n k) (ys : List (Rec.Circuit n k)) :=
  ys.foldl (fun t y => (min t.1 y.size, min t.2 y.randCount)) (x.size, x.randCount)

private def prices (n k : ℕ) : Bool :=
  let c := cgvA2B n k
  let x := sparseRecA2B n k
  let s := thenRefresh x (sparseRecA2B_interfaces n k).1
  let a := [ksCgvA2B n k, recA2B n k, xorRecA2B n k, s]
  let b := piniRecB2A n k
  minimum c a == minimum c [s] &&
  minimum c (piniRecA2B n k :: x :: a) == minimum c [x] &&
  minimum b [recB2A n k, xorRecB2A n k, ksB2A n k, bczB2A n k, coronB2A n k] ==
    minimum b [PINIMixed.prefixB n k]

#guard (List.range 8).all fun n => [0, 1, 2, 3, 4, 8, 16, 32].all (prices n)

#guard (List.range 129).all fun n =>
  Direct.leftCount n ≤ Direct.mass n && Direct.mass n ≤ n * (Nat.log 2 n + 1)

#guard (List.range 9).all fun n => [0, 1, 2, 3, 4, 8, 12, 16].all fun k =>
  let s := thenRefresh (sparseRecA2B n k) (sparseRecA2B_interfaces n k).1
  let c := cgvA2B n k
  decide ((6 ≤ n ∨ 12 ≤ k) → s.size ≤ c.size ∧ s.randCount ≤ c.randCount)

end Masking.PINIConv
