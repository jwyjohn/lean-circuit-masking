/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.BestPaths
import Masking.Explore.PINIConv.RefreshConversions
import Masking.Explore.PINIConv.RecWidth
import Masking.Explore.PINIConv.B2ACost
import Masking.Explore.PINIMixed.PrefixCosts

/-!
# Circuit counts and boundaries for conversion paths
-/

namespace Masking.PINIJoined

open PINIMixed PINIConv

private def checkCosts (n k : ℕ) : Bool :=
  let d := compactAdd n k
  let x := xorRecA2B n k
  let inputs := [recB2A n k, xorRecB2A n k, ksB2A n k]
  let outputs := [recA2B n k, x, ksCgvA2B n k]
  let g := min (prefixB n k).size (xorRecB2A n k).size
  let w := min (prefixB n k).randCount (xorRecB2A n k).randCount
  (inputs ++ [bczB2A n k, coronB2A n k]).all (fun b => g ≤ b.size && w ≤ b.randCount) &&
  outputs.all (fun a => x.size ≤ a.size && x.randCount ≤ a.randCount) &&
    inputs.all (fun b => [0,1,3].all fun m =>
      decide (m*d.size < (m+1)*b.size + m*n + x.size ↔ 2 ≤ n ∨ 0 < b.size ∨ 0 < x.size) &&
      decide (m*d.randCount < (m+1)*b.randCount + x.randCount ↔
        2 ≤ n ∨ 0 < b.randCount ∨ 0 < x.randCount)) &&
    (inputs ++ outputs).all (fun c =>
      if n < 2 then true else d.size < c.size && d.randCount < c.randCount)

#guard (List.range 6).all fun n => [0,1,2,4,8,32].all (checkCosts n)

private def start (i s p : ℕ) : ℕ :=
  if p < i then 2 else 2 ^ ((p-i)/s+1) + 2

private def boundary (n : ℕ) : Bool :=
  let g := bczGates n + 1 + n
  let w := bczRand n
  let u := 3 * (n * (n-1) / 2)
  let G := start (7*n^2) (7*n^2-2*n) g
  let W := start u u w
  compactGates n (G-1) ≤ g && g < compactGates n G &&
    prefixAddWords n (W-1) ≤ w && w < prefixAddWords n W

#guard [2,3,4,5,6,7,8].all boundary

private def slopes (n : ℕ) : Bool :=
  let g := Rec.treeSum (fun i => 7*i^2 - 2*i) n
  let w := Rec.treeSum (fun i => 3*(i*(i-1)/2)) n
  g < 2 * (7*n^2 - 2*n) && w < 2 * (3*(n*(n-1)/2))

#guard (List.range 64).all fun i => slopes (i + 2)

private def inputSteps (n k : ℕ) : Bool :=
  let u := Rec.treeSum (fun i => 7*i^2 - 2*i) n
  let v := Rec.treeSum (fun i => 3*(i*(i-1)/2)) n
  let g := u + (7*n^2 - 2*n)
  let w := v + 3*(n*(n-1)/2)
  let x := xorRecB2A n k
  let y := xorRecB2A n 1
  let d := ksRounds k - 1
  x.size == y.size + d*g && x.randCount == y.randCount + d*w &&
    w == Rec.randStep n && 2*(7*n^2 - 2*n) ≤ g && g < Rec.gateStep n &&
    2*(3*(n*(n-1)/2)) ≤ w

#guard [2,3,4,5].all fun n => [0,1,2,3,4,8,32].all (inputSteps n)

private def growth (n k m : ℕ) : Bool :=
  let g := min (min (bczGates n) (coronGates n) + 1) ((xorRefreshAdder k).b2aGates n)
  let r := ksRounds k
  let w := min (bczRand n) (recB2ARand n k)
  let a := Rec.treeSum (xorRefreshAdder k).nodeGates n
  let G := (m+1)*g + m*n + a
  let W := (m+1)*w + recA2BRand n k
  r*n^2 ≤ 2*G && G ≤ (25*m+40)*r*n^2 && r*n^2 ≤ 2*W && W ≤ (6*m+10)*r*n^2

#guard [2,3,4,8,16].all fun n => [0,1,2,8,32,256].all fun k =>
  [0,1,2,15].all (growth n k)

private def lengths (n m : ℕ) : Bool :=
  let g := Rec.treeSum (fun i => 7*i^2 - 2*i) n
  let w := Rec.treeSum (fun i => 3*(i*(i-1)/2)) n
  let b := min (bczGates n) (coronGates n) + 1
  let a := Rec.treeSum (xorRefreshAdder 1).nodeGates n
  let p := 3*(n*(n-1)/2)
  let G := start (m*(7*n^2)) (m*(7*n^2-2*n)-g) ((m+1)*b + m*n + a)
  let W := start (m*p) (m*p-w) ((m+1)*bczRand n + recA2BRand n 1)
  [G-1,G,W-1,W].all fun k =>
    let A := Rec.treeSum (xorRefreshAdder k).nodeGates n
    decide ((m+1)*b + m*n + A < m*compactGates n k) == decide (G ≤ k) &&
      decide ((m+1)*bczRand n + recA2BRand n k < m*prefixAddWords n k) == decide (W ≤ k)

#guard [2,3,4,5,6,7,8].all fun n => [2,3,15].all (lengths n)

end Masking.PINIJoined
