/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Verified decisions for refresh, conversion and separation examples

The guards evaluate the larger refresh cases. Each example uses a decision
equivalence and kernel reduction. Synchronous elaboration includes the proof
check in the time of each command.
-/

namespace MaskingTest.FastCheck.Cross

open Masking Masking.FastCheck

set_option Elab.async false

/-! ### Four Boolean shares -/

#time #guard fastIsSNI (ringRefresh 4 1) 3
#time #guard !fastIsSNI (fourRefresh 1) 3
#time #guard fastIsSNI (fourRefresh 2) 2

/-! ### Two conversions with one random word -/

#time example : IsSNI ((goubinB2AOneRand 2).toGadget (wordInterp 2)) 1 :=
  (fastIsSNI_iff (goubinB2AOneRand 2) 1).mp (by decide +kernel)

#time example : IsPINI ((goubinB2AOneRand 1).toGadget (wordInterp 1)) 2 :=
  (fastIsPINI_iff (goubinB2AOneRand 1) 2).mp (by decide +kernel)

#time example : IsSNI ((oneWordB2A 2).toGadget (wordInterp 2)) 1 :=
  (fastIsSNI_iff (oneWordB2A 2) 1).mp (by decide +kernel)

#time example :
    IsProbingSecure ((oneWordB2A 2).toGadget (wordInterp 2)) (xorEncoding 2 2) 1 :=
  (fastIsProbingSecure_iff (oneWordB2A 2) (xorEncoding 2 2) 1).mp (by decide +kernel)

/-! ### A positive modulus -/

/-- For a positive modulus the elements of ZMod are already indexed by Fin. -/
local instance modModel (q : ℕ) : Model.{0, 0} (modSignature (q + 1)) (ZMod (q + 1)) where
  interp := modInterp (q + 1)
  radix := q + 1
  digit := Equiv.refl (Fin (q + 1))
  compile c := direct c (modInterp (q + 1)) (Equiv.refl (Fin (q + 1)))

#time example : IsNI ((b2aBit 2 3).toGadget (modInterp 3)) 1 :=
  (fastIsNI_iff (b2aBit 2 3) 1).mp (by decide +kernel)

#time example : ¬ IsSNI ((b2aBit 2 3).toGadget (modInterp 3)) 1 :=
  (fastIsSNI_iff (b2aBit 2 3) 1).not.mp (by decide +kernel)

#time example : IsSNI ((b2aBit 2 4).toGadget (modInterp 4)) 1 :=
  (fastIsSNI_iff (b2aBit 2 4) 1).mp (by decide +kernel)

/-! ### A semantic gadget with two inputs and no random bits -/

private def digit : BitVec 1 ≃ Fin 2 := BitVec.equivFin.toEquiv

private def inputs :=
  functionIndex (Equiv.refl (Fin 2)) (functionIndex (Equiv.refl (Fin 2)) digit)

private def probes : Samples (Option (Fin 2 × Fin 2)) :=
  Samples.ofIndex ((Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm)

private def row (x : Fin 2 → Fin 2 → BitVec 1) (r : Unit) :=
  fun w => (crossXor 0 1).wire w x r

#time example : IsProbingSecure (crossXor 0 1) (xorEncoding 2 1) 1 :=
  (probing_iff (crossXor 0 1) (xorEncoding 2 1) (Samples.ofIndex inputs)
    (functionIndex (Equiv.refl _) digit) digit (Samples.ofIndex finOneEquiv.symm)
    probes row id (fun _ _ _ => rfl) 1).mp (by decide +kernel)

#time example : ¬ IsNI (crossXor 0 1) 1 :=
  ((prepare (crossXor 0 1) (Equiv.refl _) inputs digit (Samples.ofIndex finOneEquiv.symm)
    probes row id (fun _ _ _ => rfl)).ni_iff 1).not.mp (by decide +kernel)

end MaskingTest.FastCheck.Cross
