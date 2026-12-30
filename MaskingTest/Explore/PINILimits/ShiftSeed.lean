/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.ShiftSeed
import Masking.Tools.FastCheck.Decide

/-! Test the shifted seed for zero, one and two updates. -/

namespace Masking.PINILimits

private def check (k : ℕ) : Bool :=
  let c := shiftSeed k
  MaskedCircuit.buildOk 1 2 2 1 1 (shiftSeedBody k) &&
  (c.size == 11 + 5 * (k-2)) && (c.randCount == 1) &&
  decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
    (xorEncoding 2 k) fun s => s) && fastIsPINI c 1 && fastIsSNI c 1

#guard check 2
#guard check 3
#guard check 4

end Masking.PINILimits
