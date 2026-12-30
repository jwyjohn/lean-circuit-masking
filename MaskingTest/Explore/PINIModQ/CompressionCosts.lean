/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.CompressionPrice
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix

private def measure (p : ℕ × ℕ) :=
  let (n,d) := p
  let k := Compress.width n 3329 d
  let a := compressQ n k 3329 d
  let b := robustCompressQ n k 3329 d
  (n,d,k,a.size,b.size,b.regCount,b.randCount,csaDepth n k,k*b.randCount)

private def rows := [1,4,10].flatMap fun d => [2,3,4].map fun n => (n,d)

#guard rows.map measure ==
  [(2,1,27,230,414,184,10,12,270),(3,1,27,551,992,441,33,14,891),
   (4,1,28,1054,1902,848,72,16,2016),(2,4,30,240,424,184,10,12,300),
   (3,4,30,566,1007,441,33,14,990),(4,4,31,1074,1922,848,72,16,2232),
   (2,10,36,296,516,220,12,14,432),(3,10,36,680,1199,519,39,16,1404),
   (4,10,37,1266,2250,984,84,18,3108)]

private def reference (p : ℕ × ℕ) :=
  let (n,d) := p
  let l := 2^d-1
  let g := intervalQGates n 13 + l*Windows.stepG n 13 - n
  let r := intervalQRegs n 13 + l*Windows.stepR n 13
  let w := intervalQWords n 13 + l*Windows.stepW n 13
  (n,d,g-r,g,r,w,Nat.clog 2 n*RegSum.depth 13 + addDepth 13,w*13)

#eval rows.map reference

private def prices (n d : ℕ) : Bool :=
  let k := Compress.width n 3329 d
  let g := Compress.prepGates n k 3329 + csaGates n k + n
  let (_,_,a,b,r,w,h,t) := reference (n,d)
  decide (g-csaRegs n k < a ∧ g < b ∧ csaRegs n k < r ∧ csaWords n k < w ∧
    csaDepth n k < h ∧ k*csaWords n k < t)

#guard [2,3,4].all fun n => (List.range 13).all fun i => prices n (i+1)

private def referenceRun (d : ℕ) (x : Fin 2 → Fin 3) : Bool :=
  let a := windowCompressQ 2 3 3 d
  let z : Fin 1 → Fin 2 → BitVec 3 := fun _ j => BitVec.ofNat 3 (x j)
  let t := fun j : Fin a.randCount => BitVec.ofNat 3 (5*j.val)
  let y := FastCheck.execute a.toMaskedCircuit (regInterp (wordInterp 3)) z t
  (xorSum fun j => y.read (a.out 0 j)).toNat ==
    compressValue 3 d (((x 0).val+(x 1).val)%3)

#guard [1,2,3].all fun d => decide (∀ x, referenceRun d x)

private def checkIntervals (q d x : ℕ) : Bool :=
  let e := fun i => (i*q-q/2-1)/2^d + 1
  let f := ((List.range (2^d-1)).map fun j =>
    if e (j+1) ≤ x ∧ x < e (j+2) then j+1 else 0).foldl (· ^^^ ·) 0
  f == compressValue q d x

#guard (List.range 32).all fun q => (List.range 7).all fun d =>
  (List.range (q+1)).all (checkIntervals (q+1) d)

end Masking.PINIModQ
