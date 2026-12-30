/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.TwentyThree
import Masking.Tools.FastCheck.Decide

/-! A finite check of all inputs and all words for the four-bit conversion. -/

namespace Masking.PINILimits

#guard MaskedCircuit.buildOk 1 2 2 1 1 twentyThreeBody
#guard twentyThree.size == 23
#guard decide (Implements (twentyThree.toGadget (wordInterp 4)) (addEncoding 2 (BitVec 4))
  (xorEncoding 2 4) fun s => s)
#guard fastIsPINI twentyThree 1
#guard fastIsSNI twentyThree 1

end Masking.PINILimits
