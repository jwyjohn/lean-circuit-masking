/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Thirteen
import Masking.Tools.FastCheck.Decide

/-! Check the joint gate and random word costs of the three-bit conversions. -/

namespace Masking.PINILimits

#guard fastIsPINI thirteen 1
#guard !fastIsSNI thirteen 1
#guard MaskedCircuit.buildOk 1 2 2 1 1 strongThreeBody
#guard strongThree.size == 15 && strongThree.randCount == 1
#guard decide (Implements (strongThree.toGadget (wordInterp 3))
  (addEncoding 2 (BitVec 3)) (xorEncoding 2 3) fun s => s)
#guard fastIsSNI strongThree 1

end Masking.PINILimits
