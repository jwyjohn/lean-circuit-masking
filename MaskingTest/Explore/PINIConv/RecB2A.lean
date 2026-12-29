/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RecB2AProgram
import Masking.Tools.FastCheck.Decide

/-!
# Tests of the recursive Boolean to arithmetic conversion
-/

namespace Masking.PINIConv

private def check (n k : ℕ) : Bool :=
  let s := FastCheck.wordSupport (recB2A n k)
  s.ni (n - 1) && s.sni (n - 1) && s.pini (n - 1)

#guard [1, 2].all fun k => [0, 1, 2].all fun n => check n k

private def correct (n k : ℕ) : Bool :=
  let c := recB2A n k
  let e := FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv
  (List.finRange ((2 ^ k) ^ n)).all fun i =>
    let x := e.symm i
    [0, 1, 2, 3].all fun a =>
      let row := FastCheck.execute c (wordInterp k) (fun _ => x)
        (fun j => BitVec.ofNat k (a * (j.val + 1) + j.val / 3))
      (List.ofFn fun j => row.read (c.out 0 j)).sum == xorSum x

#guard [1, 2].all fun k => (List.range 6).all fun n => correct n k
#guard (List.range 8).all fun n => [0, 1, 2, 3, 4, 5, 6, 10, 32].all fun k =>
  MaskedCircuit.buildOk 1 n n 1 (recB2ARand n k) (recB2ABody n k) &&
  (recB2A n k).size == recB2AGates n k && (recB2A n k).randCount == recB2ARand n k

#guard (List.range 25).all fun n => [0, 1, 2, 4, 6, 32, 64].all fun k =>
  let t := ksRounds k * n ^ 2
  recB2AGates n k ≤ 29 * t && recB2ARand n k ≤ 7 * t &&
    (n < 2 || (6 * t ≤ recB2AGates n k && t ≤ 2 * recB2ARand n k))

end Masking.PINIConv
