/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# One-probe decisions on two additive input shares

Each check uses the word model and the additive decoder. Synchronous elaboration
includes the kernel check in the time of each example.
-/

namespace MaskingTest.FastCheck.Cross2

open Masking

set_option Elab.async false

#time example :
    IsProbingSecure ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) 1 :=
  (fastIsProbingSecure_iff (a2bTwoBit.circuit 2) (addEncoding 2 (BitVec 2)) 1).mp
    (by decide +kernel)

#time example :
    IsProbingSecure ((a2bTwoBitNoRand.circuit 2).toGadget (wordInterp 2))
      (addEncoding 2 (BitVec 2)) 1 :=
  (fastIsProbingSecure_iff (a2bTwoBitNoRand.circuit 2) (addEncoding 2 (BitVec 2)) 1).mp
    (by decide +kernel)

private def sumZero : UniformA2B := ⟨0, [(.add, [0, 1]), (.const 0, [])], (2, 3)⟩

#time example :
    ¬ IsProbingSecure ((sumZero.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) 1 :=
  (fastIsProbingSecure_iff (sumZero.circuit 2) (addEncoding 2 (BitVec 2)) 1).not.mp
    (by decide +kernel)

#time example :
    IsProbingSecure ((shortA2B 3).toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3)) 1 :=
  (fastIsProbingSecure_iff (shortA2B 3) (addEncoding 2 (BitVec 3)) 1).mp
    (by decide +kernel)

end MaskingTest.FastCheck.Cross2
