/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RecA2B
import Masking.Tools.FastCheck.Decide

/-!
# Tests for the balanced arithmetic to Boolean conversion
-/

namespace Masking.PINIConv

private def decisions {n k : ℕ} (c : Rec.Circuit n k) : Bool :=
  fastIsNI c (n - 1) && fastIsSNI c (n - 1) && fastIsPINI c (n - 1)

#guard [1, 2].all fun k => [0, 1, 2].all fun n => decisions (recA2B n k) &&
  decide (Implements ((recA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
    (xorEncoding n k) fun s => s)

#guard [1, 2].all fun k => [2, 3, 4].all fun n => decisions (fullRefresh n k)

private def inputsCorrect (n k : ℕ) : Bool :=
  let c := recA2B n k
  let e := FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv
  (List.finRange ((2 ^ k) ^ n)).all fun i =>
    let x := e.symm i
    [0, 1, 2, 3].all fun a =>
      let row := FastCheck.execute c (wordInterp k) (fun _ => x)
        (fun j => BitVec.ofNat k (a * (j.val + 1) + j.val / 3))
      xorSum (fun j => row.read (c.out 0 j)) == (List.ofFn x).sum

#guard [1, 2].all fun k => [3, 4, 5].all fun n => inputsCorrect n k

example (n k : ℕ) :
    fastIsNI (recA2B n k) (n - 1) = true ∧ fastIsSNI (recA2B n k) (n - 1) = true ∧
    fastIsPINI (recA2B n k) (n - 1) = true :=
  ⟨(fastIsNI_iff _ _).mpr (recA2B_isNI n k), (fastIsSNI_iff _ _).mpr (recA2B_isSNI n k),
    (fastIsPINI_iff _ _).mpr (recA2B_isPINI n k _)⟩

#guard (List.range 5).all fun m => [0, 1, 2, 4, 6, 10, 32, 64].all fun k =>
  let n := 2 ^ m
  let u := 2 * n * (n - 1)
  let v := m * n
  let r := ksRounds k
  recA2BGates n k == (8 + 9 * (r - 1)) * u + 2 * (n - 1) - (1 + 3 * (r - 1)) * v &&
  recA2BRand n k == (3 * r + 1) * (u - v) / 2

#guard (List.range 45).all fun n => [1, 2, 4, 64].all fun k =>
  let t := ksRounds k * n ^ 2
  recA2BGates n k ≤ 18 * t && recA2BRand n k ≤ 4 * t &&
  (n < 2 || (6 * t ≤ recA2BGates n k && t ≤ 2 * recA2BRand n k))

#guard (List.range 9).all fun n => [0, 1, 2, 3, 4, 5, 6, 10, 32].all fun k =>
  MaskedCircuit.buildOk 1 n n 1 (recA2BRand n k) (recA2BBody n k) &&
  (recA2B n k).size == recA2BGates n k && (recA2B n k).randCount == recA2BRand n k

end Masking.PINIConv
