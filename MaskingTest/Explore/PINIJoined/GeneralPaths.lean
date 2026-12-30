/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.GeneralWidths

namespace Masking.PINIJoined

open PINIMixed PINIConv

private def casesAt (n k : ℕ) : Bool :=
  let bs := [bczB2A n k,coronB2A n k,ksB2A n k,recB2A n k,xorRecB2A n k,piniRecB2A n k]
  let as := [recA2B n k,xorRecA2B n k,ksCgvA2B n k,piniRecA2B n k,
    sparseRecA2B n k,strongSparseA2B n k]
  let d := compactAdd n k
  let z := sparseRecA2B n k
  let b := prefixB n k
  let p := piniRecB2A n k
  let g := min b.size p.size
  let w := min b.randCount p.randCount
  let inputs := bs.map fun c => (c.size,c.randCount)
  let outputs := as.map fun c => (c.size,c.randCount)
  [0,1,2,3,15].all fun m =>
    let G := (m+1)*g + m*n + z.size
    let W := (m+1)*w + z.randCount
    G == generalGates n k m && W == generalWords n k m &&
    decide (G < pathGates n k m ↔ 2 ≤ n) &&
    decide (W < pathWords n k m ↔ 2 ≤ n) &&
    decide (G < m*d.size ↔ 2 ≤ n ∧ gateStart n b.size ≤ k ∧ generalGateLength n k ≤ m) &&
    decide (W < m*d.randCount ↔ 2 ≤ n ∧ wordStart n b.randCount ≤ k ∧ generalWordLength n k ≤ m) &&
    (inputs.all fun (s,t) => outputs.all fun (u,v) =>
      G ≤ (m+1)*s + m*n + u && W ≤ (m+1)*t + v) &&
    (if m == 1 then decide (d.size < G ↔ 2 ≤ n) && decide (d.randCount < W ↔ 2 ≤ n)
     else true) &&
    decide (G < m*d.size ↔ (m+1)*b.size + m*n + z.size < m*d.size) &&
    decide (W < m*d.randCount ↔ (m+1)*b.randCount + z.randCount < m*d.randCount)

#guard (List.range 6).all fun n => [0,1,2,3,4,8,16,32].all (casesAt n)

#guard (generalGates 2 8 1,generalWords 2 8 1) == (98,13)

private def comparisons (n k m : ℕ) : Bool :=
  let g := gateMatch n m
  let w := wordMatch n m
  let G := m*compactGates n k
  let W := m*prefixAddWords n k
  decide (compare (generalGates n k m) G ≠ compare (pathGates n k m) G ↔
    2 ≤ n ∧ 2 ≤ m ∧ g ≤ k ∧ k < gateWidth n m) &&
  decide (compare (generalWords n k m) W ≠ compare (pathWords n k m) W ↔
    2 ≤ n ∧ 2 ≤ m ∧ w ≤ k ∧ k < wordWidth n m)

#guard (List.range 6).all fun n => [0,1,2,3,4,6,8,10,16,18,32].all fun k =>
  [0,1,2,3,15].all (comparisons n k)

private def adjacent (n m : ℕ) : Bool :=
  let G := generalGateWidth n m
  let W := generalWordWidth n m
  let X := gateMatch n m
  let Y := wordMatch n m
  let b := min (bczGates n) (coronGates n) + 1
  [G-1,G,W-1,W,X-1,X,Y-1,Y].all fun k =>
    let a := piniRecA2BGates n k - Direct.leftCount n
    let v := piniRecA2BRand n k
    decide ((m+1)*b + m*n + a < m*compactGates n k ↔ G ≤ k) &&
      decide ((m+1)*bczRand n + v < m*prefixAddWords n k ↔ W ≤ k) &&
      decide ((m+1)*b + m*n + a ≤ m*compactGates n k ↔ X ≤ k) &&
      decide ((m+1)*bczRand n + v ≤ m*prefixAddWords n k ↔ Y ≤ k)

#guard [2,3,4,5,6,7,8].all fun n => [2,3,15].all (adjacent n)

#guard ([2,3,4,8].map fun n => [2,3,15].map fun m =>
  (generalGateWidth n m,generalWordWidth n m)) ==
    [[(4,6),(2,4),(2,2)],[(10,10),(4,4),(2,2)],[(18,18),(6,6),(2,4)],
     [(8796093022210,2147483650),(8194,4098),(34,34)]]

private def row (n k : ℕ) :=
  let b := min (min (bczGates n) (coronGates n) + 1) (piniRecB2AGates n k)
  let w := min (bczRand n) (piniRecB2ARand n k)
  [1,3,15].map fun m =>
    let g := (m+1)*b + m*n + (piniRecA2BGates n k - Direct.leftCount n)
    let v := (m+1)*w + piniRecA2BRand n k
    (min g (m*compactGates n k),min v (m*prefixAddWords n k))

private def selected (n k m : ℕ) :=
  if m = 1 ∨ (n = 8 ∧ (k < 64 ∨ m < 15)) then
    (m*compactGates n k,m*prefixAddWords n k)
  else
    let b := if n = 2 then coronGates n+1 else bczGates n+1
    ((m+1)*b + m*n + (piniRecA2BGates n k - Direct.leftCount n),
      (m+1)*bczRand n + piniRecA2BRand n k)

#guard [2,3,4,8].all fun n => [8,16,32,64].all fun k =>
  row n k == [1,3,15].map (selected n k)

#guard ([2,3,4,8].flatMap fun n => [8,16,32,64].map (row n)) == [
  [(76,9),(122,17),(266,41)],[(100,12),(146,20),(290,44)],
  [(124,15),(170,23),(314,47)],[(148,18),(194,26),(338,50)],
  [(177,27),(406,64),(874,148)],[(234,36),(487,76),(955,160)],
  [(291,45),(568,88),(1036,172)],[(348,54),(649,100),(1117,184)],
  [(320,54),(843,144),(1971,360)],[(424,72),(995,168),(2123,384)],
  [(528,90),(1147,192),(2275,408)],[(632,108),(1299,216),(2427,432)],
  [(1312,252),(3936,756),(19680,3780)],[(1744,336),(5232,1008),(26160,5040)],
  [(2176,420),(6528,1260),(32640,6300)],[(2608,504),(7824,1512),(33859,6776)]]

end Masking.PINIJoined
