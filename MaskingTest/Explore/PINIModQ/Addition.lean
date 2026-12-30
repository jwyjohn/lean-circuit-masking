/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Addition
import Masking.Tools.FastCheck.Decide

/-!
# Checks for the difference refresh and modular addition

Use `lake env lean --run` with `sum`, `sni` or `pini` for the three
long enumerations. Each run checks the original circuit on its full tape space.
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
#guard checkSum 2 2 false
#guard checkSum 3 3 false
#guard checkSum 3 4 false
#guard checkSum 4 5 false
#guard checkReduce 2 2 2
#guard fastIsNI (reduceQ 2 2 2) 1
#guard fastIsPINI (reduceQ 2 2 2) 1
#guard fastIsSNI (reduceQ 2 2 2) 1

example : fastIsSNI (reduceQ 2 3 3) 1 = true :=
  (fastIsSNI_iff _ _).mpr (reduceQ_isSNI 2 3 3)

example : fastIsPINI (reduceQ 2 3 4) 1 = true :=
  (fastIsPINI_iff _ _).mpr (reduceQ_isPINI 2 3 4 1)

private theorem row_sum {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) 2 2)
    (x : Fin 2 → Fin 2 → BitVec k) (r : Fin c.randCount → BitVec k) :
    (xorSum fun j => (FastCheck.execute c (wordInterp k) x r).read (c.out 0 j)) =
      xorSum ((c.toGadget (wordInterp k)).output x r 0) := by
  exact congrArg xorSum (funext fun j => FastCheck.execute_get c (wordInterp k) x r (c.out 0 j))

example (k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) : checkSum k q true = true := by
  let idx := FastCheck.functionIndex (Equiv.refl (Fin 2))
    (FastCheck.functionIndex (Equiv.refl (Fin 2)) (BitVec.equivFin (m := k)).toEquiv)
  simp only [checkSum, List.all_eq_true, row_sum]
  intro i _
  split
  · rename_i h
    rw [List.all_eq_true]
    intro r _
    rw [beq_iff_eq]
    have good : ResidueOperands q (idx.symm i) := by
      intro j
      fin_cases j
      · exact h.1
      · exact h.2
    exact addQ_correct 2 k q hq hk (idx.symm i) r 0 good
  · rfl

/-- Run one exhaustive check with a separate time budget. -/
def checkAddition (name : String) : IO Unit := do
  let ok ← match name with
    | "sum" => pure (checkSum 2 2 true)
    | "sni" => pure (fastIsSNI (reduceQ 2 3 3) 1)
    | "pini" => pure (fastIsPINI (reduceQ 2 3 4) 1)
    | _ => throw (IO.userError "Expected sum, sni or pini")
  unless ok do throw (IO.userError s!"Failed exhaustive check {name}")
  IO.println s!"Passed exhaustive check {name}"

end Masking.PINIModQ

/-- Select one of the three long checks for this test file. -/
def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "Expected one check name")
  Masking.PINIModQ.checkAddition name
