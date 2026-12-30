/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Active

/-! Count gates after omitting constants and shifts by zero or at least the width. -/

namespace Masking.PINILimits

#guard (goubinB2AOneRand 3).countOps activeOp == 7
#guard thirteen.countOps activeOp == 13
#guard !(activeOp (k := 3) (.const 7))
#guard !(activeOp (k := 3) (.shr 0))
#guard !(activeOp (k := 3) (.shl 3))
#guard activeOp (k := 3) (.shr 1)
#guard (goubinB2AOneRand 3).countOps residualOp == 0
#guard thirteen.countOps residualOp == 3

example : 6 ≤ (goubinB2AOneRand 3).size :=
  six_le_size_of_no_residual le_rfl (by decide)
    (.inl ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk 3),
      goubinB2AOneRand_implements 3,(goubinB2AOneRand_isSNI 3).isPINI_each_order 1⟩)

end Masking.PINILimits
