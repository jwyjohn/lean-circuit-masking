/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Prefix
import Masking.Tools.FastCheck.Decide

/-!
# Checks for the prefix adder with one operand refresh

At two and three bits the decision enumerates the full circuit. At four
bits we check each type of nonlinear or binary component and execute
the whole circuit on every input sharing with a fixed tape.
-/

namespace Masking.PINIJoined

open PINIConv

private def checkInput {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (x : Fin 2 → Fin n → BitVec k) (ρ : ℕ → ℕ) : Bool :=
  let row := FastCheck.execute c (wordInterp k) x (fun j => BitVec.ofNat k (ρ j.val))
  xorSum (fun j => row.read (c.out 0 j)) == xorSum (x 0) + xorSum (x 1)

private def everyInput {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n) :
    Bool :=
  let index := FastCheck.functionIndex (Equiv.refl (Fin 2))
    (FastCheck.functionIndex (Equiv.refl (Fin n)) (BitVec.equivFin (m := k)).toEquiv)
  (List.finRange (((2 ^ k) ^ n) ^ 2)).all fun j =>
    checkInput c (index.symm j) (fun i => 5 * i + 1)

#guard fastIsPINI (ksPiniAdd 2 2) 1
#guard everyInput (ksPiniAdd 2 2)
#guard everyInput (ksPiniAdd 2 3)
#guard fastIsSNI (fullRefresh 2 4) 1
#guard fastIsSNI (iswMul 2 4) 1
#guard fastIsPINI (xorGadget 2 4) 1
#guard everyInput (ksPiniAdd 2 4)
#guard checkInput (ksPiniAdd 2 4) ![![15, 0], ![1, 0]] (fun _ => 0)
#guard checkInput (ksPiniAdd 2 4) ![![13, 2], ![7, 4]] (fun i => 15 - i)
#guard fastIsPINI (ksPiniAdd 2 3) 1

end Masking.PINIJoined
