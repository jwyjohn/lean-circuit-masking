/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.SmallUpper
import Masking.Tools.FastCheck.Decide

/-! One random word hides the first carry and the final correction. -/

namespace Masking.PINILimits

#guard MaskedCircuit.buildOk 1 2 2 1 1 fifteenBody
#guard decide (Implements (fifteen.toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3))
  (xorEncoding 2 3) fun s => s)
#guard fastIsPINI fifteen 1

end Masking.PINILimits
