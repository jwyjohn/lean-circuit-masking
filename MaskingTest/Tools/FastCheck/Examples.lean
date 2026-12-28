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
#guard fastIsProbingSecure (refreshMasks 1 1) (xorEncoding 1 1) 1 ==
  decide (IsProbingSecure ((refreshMasks 1 1).toGadget (wordInterp 1)) (xorEncoding 1 1) 1)

end MaskingTest.FastCheck
