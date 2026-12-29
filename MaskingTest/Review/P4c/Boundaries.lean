/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Combined
import Masking.Explore.PINIJoined.FixedLength
import Masking.Explore.PINIJoined.Layout

/-! # Strict width boundaries and ties using actual component circuits -/

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

namespace MaskingTest.Review.P4c

private abbrev Cost := ℕ × ℕ

private def via {n k : ℕ} (b a : ConvCircuit n k) (m : ℕ) : Cost :=
  let c := addGadget n k
  ((m + 1) * b.size + m * c.size + a.size,
    (m + 1) * b.randCount + m * c.randCount + a.randCount)

private def survives (ps : List Cost) (x : Cost) : Bool :=
  !ps.any fun y => y != x && y.1 ≤ x.1 && y.2 ≤ x.2

private def nine (k : ℕ) : Bool :=
  let d := compactAdd 2 k
  let g := [4,5,6,7,8,9,10,11,12,13,14,15,18,19,20].contains k
  let e := [4,6,7,8,10,11,12].contains k
  let test (b : ConvCircuit 2 k) (first second : Bool) :=
    let results := [goubinA2BOneRand k, evenA2B k, logA2B k].map fun a =>
      let p := via b a 1
      (decide (p.1 < d.size), decide (p.2 < d.randCount))
    results == [(first,decide (4 ≤ k)),(second,decide (4 ≤ k)),(false,decide (6 ≤ k))]
  test (oneWordB2A k) g e && test (goubinB2AOneRand k) g e && test (evenB2A k) false false

private def direct (n k : ℕ) : Bool :=
  let ps := [carryAdd n k, ksPiniAdd n k, compactAdd n k].map directCost
  let small := n ≤ 1 || k ≤ 1
  ps == directCosts n k && ps.map (survives ps) ==
    [small || k ≤ 8 || k == 10 || k == 11, small, small || k == 3 || 8 ≤ k]

private def combined (k : ℕ) : Bool :=
  let bs := [oneWordB2A k, goubinB2AOneRand k, evenB2A k, bczB2A 2 k,
    coronB2A 2 k, ksB2A 2 k, recB2A 2 k, xorRecB2A 2 k]
  let as := [goubinA2BOneRand k, evenA2B k, logA2B k, ksCgvA2B 2 k, recA2B 2 k, xorRecA2B 2 k]
  let gate := via (oneWordB2A k) (twoGateA k) 1
  let word := via (goubinB2AOneRand k) (goubinA2BOneRand k) 1
  let best := via (oneWordB2A k) (combinedA k) 1
  let ps := gate :: directCosts 2 k
  let flags := [decide (4 ≤ k), decide (k ≤ 4), decide (k ≤ 1),
    k ≤ 1 || k == 3 || k == 16 || k == 17 || 21 ≤ k]
  let reps := word :: ps
  let paths := bs.flatMap fun b => as.map fun a => via b a 1
  let all := directCosts 2 k ++ paths
  paths.length == 48 && (gate == word) == decide (k ≤ 26) &&
    decide (best.1 < gate.1) == decide (25 ≤ k) && ps.map (survives ps) == flags &&
    reps.map (survives reps) == (decide (4 ≤ k) :: flags) &&
    survives all best == decide (4 ≤ k ∧ k ≤ 24) &&
    all.all (fun x => survives all x == (reps.contains x && survives reps x)) &&
    [0,1,2,3,15].all fun m =>
      let costs := bs.flatMap fun b => as.map fun a => via b a m
      let g := via (oneWordB2A k) (combinedA k) m
      let w := via (goubinB2AOneRand k) (goubinA2BOneRand k) m
      let d := compactAdd 2 k
      let repeats := (directCosts 2 k).map fun (x,y) => (m*x,m*y)
      (!(25 ≤ k && 2 ≤ m) || survives (costs ++ repeats) g) &&
      costs.all (fun p => g.1 ≤ p.1 && w.2 ≤ p.2) &&
        decide (g.1 < m * d.size) == decide (2 ≤ k ∧ (if GateWidths k then 1 else 2) ≤ m) &&
        decide (w.2 < m * d.randCount) == decide (2 ≤ k ∧ (if 4 ≤ k then 1 else 2) ≤ m)

private def widths := List.range 35 ++ [64,65,66]

#guard widths.all nine
#guard (List.range 5).all fun n => widths.all (direct n)
#guard widths.all combined
#guard widths.all fun k =>
  let a := ksCgvA2B 2 k
  let x := xorRecA2B 2 k
  let r := ksRounds k
  (a.size, a.randCount) == (30*r+2, 3*r+1) &&
    (x.size, x.randCount) == (24*r+7, 3*r+1)

#guard [0,1,2].map (fun k =>
  let h := MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k)
  (directCost (compactAfter (fourRefresh k) h), directCost (compactAdd 4 k))) ==
    [((118,15),(4,0)),((118,15),(4,0)),((118,15),(112,18))]

#guard (gateWidth 1 2, wordWidth 1 2, xorInputStep 1) == (2,4,5)
#guard (gateWidth 2 1, wordWidth 2 1) == (4,4)
#guard widths.all fun k => (xorRecB2A 1 k).size == 0 &&
  [0,1,2,15].all fun m => (pathGates 1 k m, pathWords 1 k m) == (m,0)

#guard (List.range 15).all fun m =>
  let x := via (evenB2A 2) (logA2B 2) m
  let d := compactAdd 2 2
  decide (x.1 < m * d.size) == decide (13 ≤ m) &&
    decide (x.2 < m * d.randCount) == decide (3 ≤ m)

#guard via (oneWordB2A 32) (combinedA 32) 2 == (152,19) &&
  via (oneWordB2A 32) (twoGateA 32) 2 == (164,7) &&
  (directCosts 2 32).all (fun (g,w) => 248 ≤ 2*g && 30 ≤ 2*w)

#guard directCost (compactAdd 2 32) == (124,15) &&
  via (oneWordB2A 32) (combinedA 32) 1 == (143,18) &&
  via (oneWordB2A 32) (twoGateA 32) 1 == (155,6) &&
  via (goubinB2AOneRand 32) (goubinA2BOneRand 32) 1 == (181,3)

#guard via (oneWordB2A 32) (combinedA 32) 3 == (161,20) &&
  via (oneWordB2A 32) (goubinA2BOneRand 32) 3 == (199,5)

end MaskingTest.Review.P4c
