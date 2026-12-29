/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Tree
import Masking.Tools.FastCheck.Decide

/-!
# Small residue blocks and measured costs
-/

namespace Masking.PINIModQ

private def executeTree (n k q : ℕ) (allTapes : Bool) : Bool :=
  let c := recA2BQ n k q
  let inputs := FastCheck.functionIndex (Equiv.refl (Fin n)) (Equiv.refl (Fin q))
  let tapes := FastCheck.functionIndex (Equiv.refl (Fin c.randCount))
    (BitVec.equivFin (m := k)).toEquiv
  let sample := if allTapes then (List.finRange ((2 ^ k) ^ c.randCount)).map tapes.symm
    else (List.range 3).map fun b j => BitVec.ofNat k (b + j.val * (b + 1))
  MaskedCircuit.buildOk 1 n n 1 (recA2BQRand n k) (recA2BQBody n k q) &&
    (List.finRange (q ^ n)).all fun i =>
      let x := fun j => BitVec.ofNat k (inputs.symm i j).val
      sample.all fun ρ =>
        let row := FastCheck.execute c (wordInterp k) (fun _ => x) ρ
        (xorSum fun j => row.read (c.out 0 j)).toNat == (∑ j, (x j).toNat) % q

#guard executeTree 0 3 3 true
#guard executeTree 1 3 3 true
#guard executeTree 2 1 1 true
#guard executeTree 2 2 2 true
#guard executeTree 2 3 3 false
#guard executeTree 3 3 4 false
#guard executeTree 4 3 3 false
#guard executeTree 5 3 3 false
#guard fastIsSNI (recA2BQ 2 1 1) 1
#guard fastIsPINI (recA2BQ 2 1 1) 1

private def costs (k q : ℕ) : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [2, 3, 4, 5, 6, 7, 8].map fun n =>
    let a := a2bQ n k q
    let b := recA2BQ n k q
    (n, (a.size, a.randCount), (b.size, b.randCount))

#eval costs 13 3329
#eval costs 24 8380417

#guard (List.range 9).all fun n => (List.range 10).all fun k =>
  let a := a2bQ n k 3
  let b := recA2BQ n k 3
  b.size == recA2BQGates n k && b.randCount == recA2BQRand n k &&
    decide (b.size < a.size) == (n != 2) && decide (b.randCount < a.randCount) == decide (3 ≤ n)

end Masking.PINIModQ
