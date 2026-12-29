/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumCosts

/-!
# Compiled checks on the constituent circuits

Read program lengths and declared tape widths. Add one arithmetic gate per
share. The tests do not enumerate the inputs or tapes.
-/

namespace MaskingTest.Review.P3b

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

private def two (k : ℕ) : Bool :=
  let bs := [oneWordB2A k, goubinB2AOneRand k, evenB2A k]
  let as := [goubinA2BOneRand k, evenA2B k, logA2B k]
  let d := carryAdd 2 k
  let pairs := bs.flatMap fun b =>
    as.map fun a => (2 * b.size + 2 + a.size, 2 * b.randCount + a.randCount)
  let g := 2 * (oneWordB2A k).size + 2 + (twoGateA k).size
  let w := 2 * (goubinB2AOneRand k).randCount + (goubinA2BOneRand k).randCount
  let cheap := [decide (5 ≤ k), decide (6 ≤ k), decide (k = 9 ∨ 12 ≤ k)]
  let large := [decide (9 ≤ k), decide (11 ≤ k), decide (14 ≤ k)]
  let words := [decide (4 ≤ k), decide (4 ≤ k), decide (7 ≤ k)]
  bs.map (fun b => (b.size,b.randCount)) == [(7,1),(7,1),(22,1)] &&
    as.map (fun a => (a.size,a.randCount)) ==
      [(10+5*(k-1),1),(14+6*(k-1),1),(28*ksRounds k-1,4)] &&
    decide ((logA2B k).size < (goubinA2BOneRand k).size) == decide (27 ≤ k) &&
    pairs.map (fun c => decide (c.1 < d.size)) == cheap ++ cheap ++ large &&
    pairs.map (fun c => decide (c.2 < d.randCount)) == words ++ words ++ words &&
    pairs.all (fun c => g ≤ c.1 && w ≤ c.2) &&
    pairs.contains (g,w) == decide (k ≤ 26) &&
    decide (g < d.size) == decide (5 ≤ k) && decide (w < d.randCount) == decide (4 ≤ k) &&
    (List.range 6).all fun m =>
      let a := twoGateA k
      let gc := (m+1) * (oneWordB2A k).size + m*2 + a.size
      let wc := (m+1) * (goubinB2AOneRand k).randCount + (goubinA2BOneRand k).randCount
      decide (gc < m * d.size) ==
        decide (2 ≤ k ∧ (if k = 2 then 4 else if k ≤ 4 then 2 else 1) ≤ m) &&
      decide (wc < m * d.randCount) ==
        decide (2 ≤ k ∧ (if k = 2 then 3 else if k = 3 then 2 else 1) ≤ m)

#guard (List.range 36 ++ [64,65,66]).all two

private def many (n k : ℕ) : Bool :=
  let b := bczB2A n k
  let c := coronB2A n k
  let p := prefixB n k
  let a := ksCgvA2B n k
  let d := carryAdd n k
  let g := 2*p.size + n + a.size
  let w := 2*p.randCount + a.randCount
  let j := ksRounds k
  let q := n * (n-1) / 2
  let g₀ := (p.size + a.size) / (d.size - (p.size + n))
  let w₀ := (p.randCount + a.randCount) / (d.randCount - p.randCount)
  (b.size, b.randCount) == (bczGates n + 1, bczRand n) &&
    (c.size, c.randCount) == (coronGates n + 1, coronRand n) &&
    (a.size, a.randCount) == (ksCgvGates n k + 1, ksCgvRand n k) &&
    decide (b.size < c.size) == decide (3 ≤ n) &&
    (p.size, p.randCount) == (min b.size c.size, min b.randCount c.randCount) &&
    (g,w) == (prefixGates n j, prefixWords n j) &&
    decide (g < d.size) == decide (2 ≤ n ∧ 2 ≤ k ∧ (g + 2*n^2) / (3*n^2) < k) &&
    decide (w < d.randCount) == decide (2 ≤ n ∧ 2 ≤ k ∧ w / q < k) &&
    [0,1,2,g₀,g₀+1,w₀,w₀+1].all fun m =>
      let gc := (m+1)*p.size + m*n + a.size
      let wc := (m+1)*p.randCount + a.randCount
      decide (gc < m*d.size) == decide (p.size + n < d.size ∧ g₀+1 ≤ m) &&
      decide (wc < m*d.randCount) == decide (p.randCount < d.randCount ∧ w₀+1 ≤ m)

#guard (List.range 5).all fun n =>
  [0,1,2,3,4,5,6,9,10,17,18,26,27,32,33,34,64,65,66].all (many n)

end MaskingTest.Review.P3b
