/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Program
import Masking.Tools.FastCheck.Decide

/-!
# Checks for the difference refresh and modular addition
-/

namespace Masking.PINIModQ

private def checkReduce (n k q : ℕ) : Bool :=
  let c := reduceQ n k q
  MaskedCircuit.buildOk 1 n n 1 (reduceRand n k) (reduceBody n k q) &&
    c.size == reduceGates n k + 1 &&
    decide (Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      fun s _ =>
        let d := s 0 - BitVec.ofNat k q
        if d.msb then s 0 else d)

private def checkSum (k q : ℕ) (allTapes : Bool) : Bool :=
  let c := addQ 2 k q
  let idx := FastCheck.functionIndex (Equiv.refl (Fin 2))
    (FastCheck.functionIndex (Equiv.refl (Fin 2)) (BitVec.equivFin (m := k)).toEquiv)
  let tape := FastCheck.functionIndex (Equiv.refl (Fin c.randCount))
    (BitVec.equivFin (m := k)).toEquiv
  let tapes := if allTapes then (List.finRange ((2 ^ k) ^ c.randCount)).map tape.symm
               else [fun j => BitVec.ofNat k (j.val * 7 + 3)]
  (List.finRange (((2 ^ k) ^ 2) ^ 2)).all fun i =>
    let x := idx.symm i
    let a := (xorSum (x 0)).toNat
    let b := (xorSum (x 1)).toNat
    if a < q ∧ b < q then tapes.all fun r =>
      let row := FastCheck.execute c (wordInterp k) x r
      (xorSum fun j => row.read (c.out 0 j)).toNat == (a + b) % q
    else true

#guard fastIsNI (addQ 2 1 1) 1
#guard fastIsSNI (addQ 2 1 1) 1
#guard fastIsPINI (addQ 2 1 1) 1
#guard checkSum 1 1 true
#guard checkSum 2 2 true
#guard checkSum 3 3 false
#guard checkSum 3 4 false
#guard checkSum 4 5 false
#guard checkReduce 2 2 2
#guard fastIsNI (reduceQ 2 2 2) 1
#guard fastIsPINI (reduceQ 2 2 2) 1
#guard fastIsSNI (reduceQ 2 2 2) 1
#guard fastIsSNI (reduceQ 2 3 3) 1
#guard fastIsPINI (reduceQ 2 3 4) 1

end Masking.PINIModQ
