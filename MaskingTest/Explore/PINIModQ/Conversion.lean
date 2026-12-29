/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Conversion
import Masking.Tools.FastCheck.Decide

/-!
# The conversion on small residues and words
-/

namespace Masking.PINIModQ

private def checkConversion (n k q : ℕ) (allTapes : Bool) : Bool :=
  let c := a2bQ n k q
  let idx := FastCheck.functionIndex (Equiv.refl (Fin n)) (Equiv.refl (Fin q))
  let tape := FastCheck.functionIndex (Equiv.refl (Fin c.randCount))
    (BitVec.equivFin (m := k)).toEquiv
  let tapes := if allTapes then (List.finRange ((2 ^ k) ^ c.randCount)).map tape.symm
               else (List.range 3).map fun b j => BitVec.ofNat k (j.val * (b + 1) + b)
  MaskedCircuit.buildOk 1 n n 1 (foldRand n k (n - 1)) (a2bQBody n k q) &&
    c.size == foldGates n k (n - 1) + 1 &&
    (List.finRange (q ^ n)).all fun i =>
      let x := fun (j : Fin n) => BitVec.ofNat k (idx.symm i j).val
      tapes.all fun ρ =>
        let row := FastCheck.execute c (wordInterp k) (fun _ => x) ρ
        (xorSum fun j => row.read (c.out 0 j)).toNat == (∑ j, (x j).toNat) % q

#guard checkConversion 0 3 3 true
#guard checkConversion 1 3 3 true
#guard checkConversion 2 1 1 true
#guard checkConversion 2 2 2 true
#guard fastIsNI (a2bQ 2 1 1) 1
#guard fastIsPINI (a2bQ 2 1 1) 1
#guard fastIsSNI (a2bQ 2 1 1) 1
#guard checkConversion 2 3 3 false
#guard checkConversion 2 3 4 false
#guard checkConversion 3 3 3 false
#guard checkConversion 3 4 5 false

private def outsideRange : Bool :=
  let c := a2bQ 1 3 3
  let x : Fin 1 → BitVec 3 := fun _ => 3
  let row := FastCheck.execute c (wordInterp 3) (fun _ => x) (fun _ => 0)
  (residueEncoding 1 3 3).decode x == 0 &&
    (xorSum fun j => row.read (c.out 0 j)) == 3

#guard outsideRange

#guard !(decide ((residueEncoding 2 3 3).IsPrivate 1))
#guard (residueEncoding 2 3 4).IsPrivate 1

end Masking.PINIModQ
