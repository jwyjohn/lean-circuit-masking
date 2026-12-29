/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RefreshProgram
import Masking.Tools.FastCheck.Decide

/-!
# Evaluation of the addition with a pairwise propagate refresh
-/

namespace Masking.PINIConv

private def check (n k : ℕ) : Bool :=
  let c := xorRefreshAdd n k
  let r := ksRounds k
  MaskedCircuit.buildOk 2 n n 1 (RefreshKS.words (fullRefresh n k))
    (RefreshKS.body (fullRefresh n k)) &&
  c.size + 1 + (r - 1) * (2 * n ^ 2 - n) == (ksSecAdd n k).size &&
  c.randCount == (ksSecAdd n k).randCount &&
  (List.range 16).all fun a =>
    let xs (i : Fin 2) (j : Fin n) := BitVec.ofNat k ((i.val + 1) * (a + 3) + j.val * 5)
    let row := FastCheck.execute c (wordInterp k) xs
      (fun j => BitVec.ofNat k (a * (j.val + 1) + j.val / 3))
    xorSum (fun j => row.read (c.out 0 j)) == xorSum (xs 0) + xorSum (xs 1)

#guard (List.range 7).all fun n => [0, 1, 2, 3, 4, 5, 6, 10, 32, 64].all fun k => check n k
#guard [1, 2].all fun k => fastIsNI (xorRefreshAdd 2 k) 1

private def conversions (n k : ℕ) : Bool :=
  let a := xorRecA2B n k
  let b := xorRecB2A n k
  let delta := fun i => 1 + (ksRounds k - 1) * (2 * i ^ 2 - i)
  let d := Rec.treeSum delta n
  a.size + d == (recA2B n k).size && a.randCount == (recA2B n k).randCount &&
  b.size + d + (if 2 ≤ n then delta n else 0) == (recB2A n k).size &&
  b.randCount == (recB2A n k).randCount &&
  (List.range 12).all fun u =>
    let x (j : Fin n) := BitVec.ofNat k ((u + 1) * (j.val + 3) + j.val / 2)
    let ra := FastCheck.execute a (wordInterp k) (fun _ => x)
      (fun j => BitVec.ofNat k (u * j.val + j.val / 4))
    let rb := FastCheck.execute b (wordInterp k) (fun _ => x)
      (fun j => BitVec.ofNat k (u * j.val + j.val / 4))
    xorSum (fun j => ra.read (a.out 0 j)) == (List.ofFn x).sum &&
    (List.ofFn fun j => rb.read (b.out 0 j)).sum == xorSum x

#guard (List.range 7).all fun n => [0, 1, 2, 3, 4, 6, 10, 32, 64].all fun k => conversions n k
#guard fastIsSNI (xorRecA2B 2 1) 1 && fastIsSNI (xorRecB2A 2 1) 1

end Masking.PINIConv
