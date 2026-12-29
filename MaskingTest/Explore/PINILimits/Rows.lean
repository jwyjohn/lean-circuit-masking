/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.LogA2B

/-! Small instances of the two-gate overhead and the row separation test. -/

namespace Masking.PINILimits

open PINIConv

example : (logA2B 3).size = (ksA2B 3).size + 2 := by
  rw [logA2B_size, ksA2B_size]
  decide

example : ∀ a a' : BitVec 4, (∀ b, (a + b).msb = (a' + b).msb) → a = a' := by
  decide +kernel

end Masking.PINILimits
