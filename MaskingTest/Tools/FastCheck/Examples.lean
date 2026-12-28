/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Public API and boundary cases

The examples check the theorem signatures. The guards run the decisions.
-/

namespace MaskingTest.FastCheck

open Masking

example {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (t : ℕ) :
    fastIsSNI c t = true ↔ IsSNI (c.toGadget (wordInterp k)) t :=
  fastIsSNI_iff c t

example (t : ℕ) : fastIsNI domAnd t = true ↔ IsNI (domAnd.toGadget boolInterp) t :=
  fastIsNI_iff domAnd t

example (t : ℕ) : fastIsPINI domAnd t = true ↔ IsPINI (domAnd.toGadget boolInterp) t :=
  fastIsPINI_iff domAnd t

example (t : ℕ) : fastIsProbingSecure domAnd (boolEncoding 2) t = true ↔
    IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) t :=
  fastIsProbingSecure_iff domAnd _ t

#guard fastIsSNI (fullRefresh 3 2) 2
#guard fastIsNI domAnd 0 && fastIsSNI domAnd 0 && fastIsPINI domAnd 0
#guard fastIsProbingSecure domAnd (boolEncoding 2) 0
#guard fastIsNI (xorGadget 2 0) 1
#guard fastIsSNI (xorGadget 2 0) 1
#guard fastIsPINI (xorGadget 2 0) 1

private def lifted : MaskedCircuit boolSignature (ULift.{1} (Fin 1)) (ULift.{2} (Fin 1)) 1 1 where
  inputCount := 1
  randCount := 0
  size := 0
  program := .empty
  src _ := .inl (⟨0⟩, 0)
  out _ _ := some (.input 0)

example (t : ℕ) : fastIsNI lifted t = true ↔ IsNI (lifted.toGadget boolInterp) t :=
  fastIsNI_iff lifted t

#guard fastIsNI lifted 1 && decide (IsNI (lifted.toGadget boolInterp) 1)
#guard fastIsPINI lifted 1 && decide (IsPINI (lifted.toGadget boolInterp) 1)
#guard fastIsSNI lifted 1 == decide (IsSNI (lifted.toGadget boolInterp) 1)
#guard fastIsProbingSecure lifted (boolEncoding 1) 1 ==
  decide (IsProbingSecure (lifted.toGadget boolInterp) (boolEncoding 1) 1)

private def emptyCircuit : MaskedCircuit boolSignature (Fin 1) (Fin 0) 2 0 where
  inputCount := 0
  randCount := 0
  size := 0
  program := .empty
  src := Fin.elim0
  out := Fin.elim0

private def unequal : Encoding 2 Bool := ⟨fun x => x 0 && x 1⟩
private def missing : Encoding 2 Bool := ⟨fun _ => true⟩

#guard fastIsProbingSecure emptyCircuit unequal 3 ==
  decide (IsProbingSecure (emptyCircuit.toGadget boolInterp) unequal 3)
#guard fastIsProbingSecure emptyCircuit missing 3 ==
  decide (IsProbingSecure (emptyCircuit.toGadget boolInterp) missing 3)
#guard fastIsSNI emptyCircuit 3 == decide (IsSNI (emptyCircuit.toGadget boolInterp) 3)
#guard !fastIsProbingSecure (refreshMasks 1 1) (xorEncoding 1 1) 1
#guard !decide (IsProbingSecure ((refreshMasks 1 1).toGadget (wordInterp 1)) (xorEncoding 1 1) 1)

private def partialCode : Encoding 1 (BitVec 2) :=
  ⟨fun x => if x 0 = 0 then 1 else 2⟩

#guard !fastIsProbingSecure (refreshMasks 1 2) partialCode 1
#guard !decide (IsProbingSecure ((refreshMasks 1 2).toGadget (wordInterp 2)) partialCode 1)

open Masking.FastCheck

example : columnInterp 0 .not (fun _ => false) ≠
    (wordInterp 0 .not (fun _ => 0)).getLsbD 0 := by decide

example (f : Finset Bool → Bool) :
    upTo 1 (fun s => if s.card = 0 then false else f s) = false := rfl

example (P : Finset (Option (Cslib.Circuits.Wire domAnd.inputCount domAnd.size))) :
    Simulatable ((domAnd.toGadget boolInterp).obs P) ((boolModel.compile domAnd).least P) := by
  rw [Support.least_eq]
  exact simulatable_leastShares _

#guard batchedSNI domAnd boolInterp finTwoEquiv.symm 1 1 1
#guard batchedSNI lifted boolInterp finTwoEquiv.symm 1 2 3 == fastIsSNI lifted 1
#guard batchedSNI (fullRefresh 2 1) (wordInterp 1) BitVec.equivFin.toEquiv 1 8 32
#guard batchedSNI (bczB2A 2 2) (wordInterp 2) BitVec.equivFin.toEquiv 1 3 5
#guard !batchedSNI (bczB2A 2 2) (wordInterp 2) BitVec.equivFin.toEquiv 2 3 5

end MaskingTest.FastCheck
