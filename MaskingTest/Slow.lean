/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Slow checks of the security notions

This file needs approximately ten minutes. It is not a part of the default build.
Use `lake build MaskingTest.Slow`.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### RefreshMasks -/

#guard decide (IsNI (gadget 2 (refreshMasks 2 2)) 2)
#guard decide (IsPINI (gadget 2 (refreshMasks 2 2)) 2)
#guard decide (IsSNI (gadget 2 (refreshMasks 2 2)) 1)
#guard decide (IsNI (gadget 1 (refreshMasks 3 1)) 3)
#guard decide (IsPINI (gadget 1 (refreshMasks 3 1)) 3)
-- With three shares, `RefreshMasks` is SNI for the order one and not for the order two.
#guard decide (IsSNI (gadget 1 (refreshMasks 3 1)) 1)
#guard !decide (IsSNI (gadget 1 (refreshMasks 3 1)) 2)

/-! ### The full refresh -/

#guard decide (IsSNI (gadget 2 (fullRefresh 2 2)) 1)
#guard decide (IsSNI (gadget 1 (fullRefresh 3 1)) 2)

/-! ### The ISW multiplication -/

#guard decide (IsSNI (gadget 1 (iswMul 2 1)) 1)
#guard !decide (IsPINI (gadget 1 (iswMul 2 1)) 1)
#guard decide (IsSNI (gadget 2 (iswMul 2 2)) 1)

end MaskingTest
