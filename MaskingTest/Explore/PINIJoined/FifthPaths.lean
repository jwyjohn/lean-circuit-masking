/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.GeneralWidths
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIModQ.IntervalComparison
import Masking.Explore.PINIMixed.RobustRecB2A

namespace Masking.PINIJoined
open PINIConv PINIMixed PINIModQ

private def sample (n k : ℕ) : Bool :=
  let bs := [bczB2A n k,coronB2A n k,ksB2A n k,recB2A n k,xorRecB2A n k,piniRecB2A n k]
  let as := [recA2B n k,xorRecA2B n k,ksCgvA2B n k,piniRecA2B n k,
    sparseRecA2B n k,strongSparseA2B n k,pairRecA2B n k,strongPairA2B n k]
  let inputs := bs.map fun c => (c.size,c.randCount)
  let outputs := as.map fun c => (c.size,c.randCount)
  let d := (compactAdd n k).randCount
  [0,1,2,3,15].all fun m =>
    let g := generalGates n k m
    let w := generalWords n k m - ksRounds k * Direct.pairCount n
    let costs := inputs.flatMap fun p => outputs.map fun q =>
      ((m+1)*p.1+m*n+q.1,(m+1)*p.2+q.2)
    costs.all (fun p => g ≤ p.1 && w ≤ p.2) && costs.any (·.1 == g) &&
      costs.any (·.2 == w) && decide (w < m*d ↔
        (m+1)*bczRand n + (pairRecA2B n k).randCount < m*d)

#guard (List.range 6).all fun n => [1,2,3,8,18].all (sample n)

#guard [(2,18),(3,16386),(4,262146)].all fun (n,b) =>
  [b-1,b,b+1].all fun k =>
    let w := 2*min (bczRand n) (piniRecB2ARand n k)+2*ksRounds k*Direct.pairCount n
    decide (w < prefixAddWords n k ↔ b ≤ k)

#guard (List.range 4).all fun n =>
  let a := robustRecA2BQ n 3 3
  let b := robustA2BQ n 3 3
  let c := robustAddQ n 3 3
  let u := robustRecB2A n 3
  decide (2*a.size+c.size < 2*b.size+c.size ↔ 2 ≤ n) &&
    decide (2*a.regCount+c.regCount < 2*b.regCount+c.regCount ↔ 2 ≤ n) &&
    decide (2*a.randCount+c.randCount < 2*b.randCount+c.randCount ↔ 3 ≤ n) &&
    (eraseRegisters a).size+a.regCount == a.size &&
    (eraseRegisters u).size+u.regCount == u.size

end Masking.PINIJoined
