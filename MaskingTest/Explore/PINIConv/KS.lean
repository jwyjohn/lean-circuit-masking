/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.KSSecurity
import Masking.Tools.FastCheck.Decide

/-!
# Checks of the prefix adder and its propagation step

The small complete checks enumerate the input sharings and random tapes.
For larger spaces we evaluate every input sharing on a fixed tape and use the
general theorem to certify the decision result. The examples are kernel proofs.
-/

namespace Masking.PINIConv

open Cslib.Circuits

private def checkAdd (n k : ℕ) : Bool :=
  decide (Implements ((ksSecAdd n k).toGadget (wordInterp k)) (xorEncoding n k)
    (xorEncoding n k) fun s _ => s 0 + s 1)

#guard checkAdd 2 1
#guard fastIsNI (ksSecAdd 2 1) 1
#guard checkAdd 2 2
#guard fastIsNI (ksSecAdd 2 2) 1
#guard checkAdd 2 3
#guard fastIsNI (ksSecAdd 2 3) 1
#guard checkAdd 3 1
#guard fastIsNI (ksSecAdd 3 1) 2

private def testAdd (n k : ℕ) (x : Fin 2 → Fin n → BitVec k) (r : ℕ → ℕ) : Bool :=
  let y := ((ksSecAdd n k).toGadget (wordInterp k)).output x (fun j => BitVec.ofNat k (r j))
  xorSum (y 0) == xorSum (x 0) + xorSum (x 1)

#guard testAdd 2 4 ![![6, 1], ![4, 5]] (fun i => 3 * i + 2)
#guard testAdd 2 4 ![![13, 2], ![10, 11]] (fun i => 15 - i)
#guard testAdd 3 2 ![![1, 3, 0], ![2, 1, 2]] (fun i => 3 * i + 1)
#guard testAdd 3 2 ![![3, 1, 1], ![3, 2, 3]] (fun i => i)

private def checkEveryInput (n k : ℕ) : Bool :=
  let c := ksSecAdd n k
  let index := FastCheck.functionIndex (Equiv.refl (Fin 2))
    (FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv)
  (List.finRange (((2 ^ k) ^ n) ^ 2)).all fun i =>
    let x := index.symm i
    let row := FastCheck.execute c (wordInterp k) x (fun j => BitVec.ofNat k (2 * j.val + 1))
    xorSum (fun j => row.read (c.out 0 j)) == xorSum (x 0) + xorSum (x 1)

#guard checkEveryInput 2 4
#guard checkEveryInput 3 2

example : fastIsNI (ksSecAdd 2 4) 1 = true :=
  (fastIsNI_iff _ _).mpr (ksSecAdd_isNI 2 4)

example : fastIsNI (ksSecAdd 3 2) 2 = true :=
  (fastIsNI_iff _ _).mpr (ksSecAdd_isNI 3 2)

private def propStep (k : ℕ) (refresh : Bool) :
    MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 (if refresh then 2 else 1) do
    let z ← Word.const 0
    let o ← Word.const (BitVec.allOnes k)
    let ps := shareIds 2 0
    let base := randId 1 2 0
    if refresh then
      let out ← ksPropM base z o 1 ps
      pure [out]
    else
      let qs ← shlSharesByM 1 ps
      let out ← iswMulM base ps qs
      pure [out]

#guard fastIsNI (propStep 4 true) 1
#guard !fastIsNI (propStep 4 false) 1
#guard !fastIsNI (propStep 2 false) 1
#guard fastIsNI (propStep 1 false) 1

#guard [0, 1, 2, 3, 4, 5, 6, 9].all fun k => [0, 1, 2, 3].all fun n =>
  MaskedCircuit.buildOk 2 n n 1 (ksAddRand n (ksRounds k)) (ksAddBody n k (ksRounds k)) &&
  (ksSecAdd n k).size == ksAddGates n (ksRounds k) + 1 &&
  (ksSecAdd n k).randCount == ksAddRand n (ksRounds k)

end Masking.PINIConv
