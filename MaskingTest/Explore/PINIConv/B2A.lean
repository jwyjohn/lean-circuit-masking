/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.B2ASecurity
import Masking.Tools.FastCheck.Decide

/-!
# Tests of the Boolean to arithmetic prefix conversion

The finite checks use the same verified support computation for NI, SNI and PINI.
-/

namespace Masking.PINIConv

private def checkB2A (n k : ℕ) : Bool :=
  let c := ksB2A n k
  let s := FastCheck.wordSupport c
  let t := n - 1
  s.ni t && s.sni t && s.pini t &&
    decide (Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) fun x => x)

#guard checkB2A 0 2
#guard checkB2A 1 2
#guard checkB2A 2 0
#guard checkB2A 2 1
#guard checkB2A 2 2
#guard checkB2A 2 3

private def checkInputs (n k : ℕ) : Bool :=
  let c := ksB2A n k
  let e := FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv
  (List.finRange ((2 ^ k) ^ n)).all fun i =>
    let x := e.symm i
    [0, 1, 2, 3].all fun a =>
      let row := FastCheck.execute c (wordInterp k) (fun _ => x)
        (fun j => BitVec.ofNat k (a * (j.val + 1) + j.val / 3))
      (List.ofFn fun j => row.read (c.out 0 j)).sum == xorSum x

#guard checkInputs 3 1
#guard checkInputs 3 2
#guard checkInputs 3 4
#guard checkInputs 4 2

example (k : ℕ) :
    Implements ((ksB2A 3 k).toGadget (wordInterp k)) (xorEncoding 3 k)
      (addEncoding 3 (BitVec k)) (fun x => x) ∧
    fastIsNI (ksB2A 3 k) 2 = true ∧ fastIsSNI (ksB2A 3 k) 2 = true ∧
    fastIsPINI (ksB2A 3 k) 2 = true :=
  ⟨ksB2A_implements 3 k, (fastIsNI_iff _ _).mpr (ksB2A_isNI 3 k),
    (fastIsSNI_iff _ _).mpr (ksB2A_isSNI 3 k), (fastIsPINI_iff _ _).mpr (ksB2A_isPINI 3 k 2)⟩

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 6, 10, 32].all fun k =>
  MaskedCircuit.buildOk 1 n n 1 (ksB2ARand n k) (ksB2ABody n k) &&
  (ksB2A n k).size == ksB2AGates n k + 1 &&
  (ksB2A n k).randCount == ksB2ARand n k

end Masking.PINIConv
