/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectB2AProgram
import Masking.Tools.FastCheck.Decide

/-!
# Small decisions and sampled ordered outputs of the masked sum
-/

namespace Masking.PINIConv

#guard [0, 1, 2].all fun n => [0, 1, 2].all fun k =>
  let c := piniRecB2A n k
  let s := FastCheck.wordSupport c
  s.sni (n - 1) && s.pini (n - 1) &&
  decide (Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
    (addEncoding n (BitVec k)) fun x => x)

private def sample (n k : ℕ) : Bool :=
  let c := piniRecB2A n k
  (List.range 12).all fun a =>
    let x := fun i : Fin n => BitVec.ofNat k (a * 37 + i.val * (a + 3) + i.val / 4)
    let tape := fun i => BitVec.ofNat k (a * (i + 1) + i / 5)
    let row := FastCheck.execute c (wordInterp k) (fun _ => x) (fun i => tape i.val)
    let results := List.ofFn fun i => row.read (c.out 0 i)
    results.sum == xorSum x && results.tail == (List.range (n - 1)).map (fun i => -tape i)

#guard (List.range 10).all fun n => [0, 1, 2, 3, 4, 9, 16, 32].all fun k =>
  let c := piniRecB2A n k
  sample n k && MaskedCircuit.buildOk 1 n n 1 (piniRecB2ARand n k) (piniRecB2ABody n k) &&
  c.size == piniRecB2AGates n k && c.randCount == piniRecB2ARand n k &&
  ((c.size < (xorRecB2A n k).size) == (2 ≤ n)) &&
  ((c.randCount < (xorRecB2A n k).randCount) == (2 ≤ n))

end Masking.PINIConv
