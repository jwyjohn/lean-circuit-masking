/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.B2AProgram
import Masking.Tools.FastCheck.Decide

/-!
# Word masks and uniform residue inputs

The three seeds in `wordTest` give one tape for each of the first two
circuits and three distinct tapes for each of the next two.
-/

namespace Masking.PINIModQ

private def wordTest (n k q : ℕ) : Bool :=
  let c := b2aQ n k q
  let inputs := FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv
  (List.finRange ((2 ^ k) ^ n)).all fun i =>
    let x := inputs.symm i
    (List.range 3).all fun b =>
      let row := FastCheck.execute c (wordInterp k) (fun _ => x)
        fun j => BitVec.ofNat k (b * (j.val + 1))
      let y := fun j => row.read (c.out 0 j)
      (List.finRange n).all (fun j => (y j).toNat < q) &&
        (∑ j, (y j).toNat) % q == (xorSum x).toNat % q

#guard wordTest 0 2 2
#guard wordTest 1 3 4
#guard wordTest 2 3 4
#guard wordTest 3 2 2
#guard fastIsSNI (b2aQ 2 1 1) 1
#guard fastIsPINI (b2aQ 2 1 1) 1

#guard [0, 1, 2, 3].all fun n =>
  let c := plainB2AQ n 2
  let inputs := FastCheck.functionIndex (Equiv.refl (Fin (n + 1)))
    (BitVec.equivFin (m := 2)).toEquiv
  (List.finRange (4 ^ (n + 1))).all fun i =>
    let x := inputs.symm i
    let y := (c.toGadget (wordInterp 2)).output (fun _ => x) (fun _ => 0) 0
    List.ofFn y == xorSum x :: List.replicate n 0
#guard fastIsPINI (plainB2AQ 0 2) 1
#guard fastIsPINI (plainB2AQ 1 2) 0
#guard !(fastIsPINI (plainB2AQ 1 2) 1)

private def residueTest (k q : ℕ) [NeZero q] : Bool :=
  let G := residueB2A 2 k q
  let tapes := FastCheck.functionIndex (Equiv.refl (Fin (secB2A 2 k q).randCount))
    (ZMod.finEquiv q).symm
  (List.finRange (2 ^ k)).all fun i =>
    let x := ![BitVec.ofNat k i.val, 1]
    (List.finRange (q ^ (secB2A 2 k q).randCount)).all fun j =>
      let y := G.output (fun _ => x) (tapes.symm j) 0
      (y 0).toNat < q && (y 1).toNat < q &&
        ((y 0).toNat + (y 1).toNat) % q == (xorSum x).toNat % q

#guard residueTest 2 3

private def residueLaw : Bool :=
  let g := residueB2A 2 2 3
  let tapes := FastCheck.functionIndex (Equiv.refl (Fin (secB2A 2 2 3).randCount))
    (ZMod.finEquiv 3).symm
  (List.finRange 3).all fun i =>
    let x := ![BitVec.ofNat 2 i.val, 0]
    let sample := (List.finRange (3 ^ (secB2A 2 2 3).randCount)).map fun j =>
      let y := g.output (fun _ => x) (tapes.symm j) 0
      ((y 0).toNat, (y 1).toNat)
    (List.range 3).all fun a => (List.range 3).all fun b =>
      sample.count (a, b) == (if (a + b) % 3 == i.val then 27 else 0)

#guard residueLaw

end Masking.PINIModQ
