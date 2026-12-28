/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Kernel proofs through the fast equivalences

Each command checks one decision by kernel reduction. Synchronous elaboration
keeps the proof check inside the interval measured by `#time`.
-/

namespace MaskingTest.FastCheck

open Masking

set_option Elab.async false

#time example : IsSNI ((fullRefresh 2 1).toGadget (wordInterp 1)) 1 :=
  (fastIsSNI_iff (fullRefresh 2 1) 1).mp (by decide +kernel)

#time example :
    ¬ IsProbingSecure ((refreshMasks 1 1).toGadget (wordInterp 1)) (xorEncoding 1 1) 1 := by
  exact (fastIsProbingSecure_iff (refreshMasks 1 1) (xorEncoding 1 1) 1).not.mp (by decide +kernel)

#time example : IsNI ((goubinB2A 1).toGadget (wordInterp 1)) 1 :=
  (fastIsNI_iff (goubinB2A 1) 1).mp (by decide +kernel)

#time example : IsPINI ((refreshMasks 2 1).toGadget (wordInterp 1)) 1 :=
  (fastIsPINI_iff (refreshMasks 2 1) 1).mp (by decide +kernel)

#time example : IsSNI (domAnd.toGadget boolInterp) 1 :=
  (fastIsSNI_iff domAnd 1).mp (by decide +kernel)

#time example : IsSNI ((iswMul 2 1).toGadget (wordInterp 1)) 1 :=
  (fastIsSNI_iff (iswMul 2 1) 1).mp (by decide +kernel)

end MaskingTest.FastCheck
