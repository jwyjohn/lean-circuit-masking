/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Thirteen
import Masking.Tools.FastCheck.Decide

/-! Small A2B identities with a shared random word. -/

namespace Masking.PINILimits.ShortCarry

private def output (a s t : BitVec 3) := ((a + t) ^^^ t) + s

#guard decide (∀ a b r : BitVec 3,
  let s := r <<< 1
  let t := (r ^^^ (a &&& b)) <<< 1
  output a s t ^^^ output b t s = a + b)

#guard MaskedCircuit.buildOk 1 2 2 1 1 thirteenBody
#guard thirteen.size == 13
#guard decide (Implements (thirteen.toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3))
  (xorEncoding 2 3) fun s => s)
#guard fastIsPINI thirteen 1

end Masking.PINILimits.ShortCarry
