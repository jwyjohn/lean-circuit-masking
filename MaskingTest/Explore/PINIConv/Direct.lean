/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.SparseProgram
import Masking.Tools.FastCheck.Decide

/-!
# Checking the split and the PINI addition on actual circuits
-/

namespace Masking.PINIConv

private def checkSmall {n k : ℕ} (c : Rec.Circuit n k) : Bool :=
  fastIsPINI c (n - 1) && decide (Implements (c.toGadget (wordInterp k))
    (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s)

#guard [0, 1, 2].all fun k => [0, 1, 2].all fun n => checkSmall (piniRecA2B n k)
#guard [0, 1, 2].all fun k => [0, 1, 2].all fun n => checkSmall (sparseRecA2B n k)

private def sample {n k : ℕ} (c : Rec.Circuit n k) : Bool :=
  (List.range 9).all fun a =>
    let x := fun i : Fin n => BitVec.ofNat k (a * 17 + i.val * (a + 1) + i.val / 3)
    let row := FastCheck.execute c (wordInterp k) (fun _ => x)
      (fun i => BitVec.ofNat k (a * (i.val + 1) + i.val / 5))
    xorSum (fun i => row.read (c.out 0 i)) == (List.ofFn x).sum

#guard (List.range 9).all fun n => [0, 1, 2, 3, 4, 7, 16, 32].all fun k =>
  let c := piniRecA2B n k
  let p := Direct.pairCount n
  let d := sparseRecA2B n k
  sample d && d.size + Direct.leftCount n == c.size && d.randCount == c.randCount &&
  MaskedCircuit.buildOk 1 n n 1 (piniRecA2BRand n k) ((Direct.sparse k).body n) &&
  MaskedCircuit.buildOk 1 n n 1 (piniRecA2BRand n k) ((Direct.dense k).body n) &&
  sample c && c.size == piniRecA2BGates n k &&
  c.size == 14 * ksRounds k * p + (5 * ksRounds k + 2) * Direct.mass n + (n - 1) &&
  c.size + 2 * p == (xorRecA2B n k).size && c.randCount + p == (recA2B n k).randCount &&
  ((c.size < (recA2B n k).size) == (2 ≤ n)) &&
  ((c.randCount < (xorRecA2B n k).randCount) == (2 ≤ n))

#guard (List.range 6).all fun h => [0, 2, 8, 32, 64].all fun k =>
  let n := 2 ^ h
  let r := ksRounds k
  let u := 2 * n * (n - 1)
  piniRecA2BGates n k == 7 * r * u + (n - 1) - 2 * (r - 1) * (h * n) &&
  piniRecA2BRand n k == 3 * r * (u - h * n) / 2

end Masking.PINIConv
