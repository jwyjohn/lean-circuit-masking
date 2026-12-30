/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIConv.DepthGrowth

/-! Read the emitted programs on both sides of the strict comparisons. -/

namespace MaskingTest.Review.P2f

open Masking Masking.PINIConv

private def prices (n k : ℕ) :=
  [pairRecA2B n k, strongPairA2B n k, piniRecA2B n k, strongSparseA2B n k].map
    fun c => (c.size,c.randCount)

#guard prices 2 3 == [(34,2),(36,3),(29,3),(30,4)]
#guard prices 2 4 == [(68,4),(70,5),(53,6),(54,7)]
#guard prices 2 8 == [(102,6),(104,7),(77,9),(78,10)]
#guard prices 3 8 == [(345,24),(351,27),(255,36),(259,39)]
#guard prices 4 32 == [(1080,80),(1092,86),(779,120),(787,126)]
#guard prices 8 32 == [(5240,440),(5296,468),(3735,660),(3779,688)]
#guard (eraseRegisters (PINIMixed.robustRecA2B 4 16)).size == 864

private def depths (n k : ℕ) :=
  [piniRecA2B n k, recA2B n k, piniRecB2A n k].map fun c => tableDepth c nonlinearCost

#guard depths 2 4 == [3,3,3]
#guard depths 3 4 == [6,6,6]
#guard depths 4 4 == [6,6,9]
#guard depths 2 8 == [4,5,4]
#guard depths 2 5 == [3,3,3]
#guard depths 2 6 == [4,5,4]

#guard (List.range 5).all fun n => [0,1,2,3,4,5,6].all fun k =>
  let d := piniRecA2B n k
  let s := sparseRecA2B n k
  let p := pairRecA2B n k
  let u := strongPairA2B n k
  let v := strongSparseA2B n k
  let save := decide (3 ≤ n ∨ (2 ≤ n ∧ 4 ≤ k))
  let split := decide (2 ≤ n)
  3*p.randCount == 2*d.randCount && 3*p.randCount == 2*s.randCount &&
    decide (p.randCount < d.randCount) == split && decide (d.size < p.size) == split &&
    decide (u.randCount < v.randCount) == split && decide (v.size < u.size) == split &&
    decide (u.randCount < d.randCount) == save && decide (u.randCount < s.randCount) == save

end MaskingTest.Review.P2f
