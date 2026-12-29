/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.CarryProgram
import Masking.Tools.FastCheck.Decide

/-!
# Modular addition with a linear carry loop
-/

namespace Masking.PINIModQ

private def costs (n k : ℕ) : Bool :=
  let a := addQ n k 3
  let c := carryAddQ n k 3
  let p := n * (n - 1) / 2
  let small := k ≤ 1 ∨ n ≤ 1
  c.size == (if small then a.size else (5 + 6 * (k - 1)) * n ^ 2 + 2 * n + 2) &&
    c.randCount == (if small then a.randCount else (2 * k + 1) * p) &&
    decide (a.size < c.size ↔ 2 ≤ n ∧ 8 ≤ k) &&
    decide (a.randCount < c.randCount ↔ 2 ≤ n ∧ 13 ≤ k) &&
    decide (c.size < a.size ↔ (2 ≤ n ∧ (k = 2 ∨ k = 4 ∨ k = 6)) ∨
      (3 ≤ n ∧ (k = 5 ∨ k = 7))) &&
    decide (c.randCount < a.randCount ↔ 2 ≤ n ∧
      (k = 2 ∨ (4 ≤ k ∧ k ≤ 8) ∨ k = 10 ∨ k = 11))

#guard (List.range 6).all fun n => (List.range 15).all (costs n)

private def sums (k q : ℕ) : Bool :=
  let c := carryAddQ 2 k q
  let idx := FastCheck.functionIndex (Equiv.refl (Fin 2))
    (FastCheck.functionIndex (Equiv.refl (Fin 2)) (BitVec.equivFin (m := k)).toEquiv)
  (List.finRange (((2 ^ k) ^ 2) ^ 2)).all fun i =>
    let x := idx.symm i
    let a := (xorSum (x 0)).toNat
    let b := (xorSum (x 1)).toNat
    if a < q ∧ b < q then
      let row := FastCheck.execute c (wordInterp k) x (fun j => BitVec.ofNat k (j.val + 1))
      (xorSum fun j => row.read (c.out 0 j)).toNat == (a + b) % q
    else true

#guard sums 2 2
#guard sums 3 3
#guard sums 3 4
#guard sums 4 5
#guard fastIsPINI (carryReduceQ 2 2 2) 1
#guard fastIsSNI (carryReduceQ 2 2 2) 1

end Masking.PINIModQ
