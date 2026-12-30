/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Compression
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline

private def both (n k q d : ℕ) (x : Fin n → ℕ) (b : ℕ) : Bool :=
  let a := robustCompressQ n k q d
  let c := compressQ n k q d
  let z : Fin 1 → Fin n → BitVec k := fun _ j => BitVec.ofNat k (x j)
  let t := fun j : Fin a.randCount => BitVec.ofNat k (b*(j.val+3))
  let y := FastCheck.execute a.toMaskedCircuit (regInterp (wordInterp k)) z t
  let w := FastCheck.execute c (wordInterp k) z t
  let s := compressValue q d ((∑ j, x j)%q)
  (xorSum fun j => y.read (a.out 0 j)).toNat == s &&
    (xorSum fun j => w.read (c.out 0 j)).toNat == s

private def allSums (n q d : ℕ) : Bool :=
  let k := Compress.width n q d
  [0,1,7].all fun b => decide (∀ x : Fin n → Fin q, both n k q d (fun j => x j) b)

#guard allSums 0 3 2
#guard allSums 1 5 4
#guard allSums 2 3 1
#guard allSums 2 4 2
#guard allSums 3 3 3
#guard !both 2 3 3 2 ![1,0] 1
#guard both 2 3 3 2 ![2,0] 1
#guard [1,4,10].all fun d =>
  both 2 (Compress.width 2 3329 d) 3329 d ![3328,834] 13

end Masking.PINIModQ
