/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Agreement with the security checks in MaskingTest.Slow

Each guard includes the full cost of the generic instance.
-/

namespace MaskingTest.FastCheck

open Masking

#guard fastIsNI (refreshMasks 2 2) 2 == decide (IsNI (gadget 2 (refreshMasks 2 2)) 2)
#guard fastIsPINI (refreshMasks 2 2) 2 == decide (IsPINI (gadget 2 (refreshMasks 2 2)) 2)
#guard fastIsSNI (refreshMasks 2 2) 1 == decide (IsSNI (gadget 2 (refreshMasks 2 2)) 1)
#guard fastIsNI (refreshMasks 3 1) 3 == decide (IsNI (gadget 1 (refreshMasks 3 1)) 3)
#guard fastIsPINI (refreshMasks 3 1) 3 == decide (IsPINI (gadget 1 (refreshMasks 3 1)) 3)
#guard fastIsSNI (refreshMasks 3 1) 1 == decide (IsSNI (gadget 1 (refreshMasks 3 1)) 1)
#guard fastIsSNI (refreshMasks 3 1) 2 == decide (IsSNI (gadget 1 (refreshMasks 3 1)) 2)

#guard fastIsSNI (fullRefresh 2 2) 1 == decide (IsSNI (gadget 2 (fullRefresh 2 2)) 1)
#guard fastIsSNI (fullRefresh 3 1) 2 == decide (IsSNI (gadget 1 (fullRefresh 3 1)) 2)
#guard fastIsSNI (iswMul 2 1) 1 == decide (IsSNI (gadget 1 (iswMul 2 1)) 1)
#guard fastIsPINI (iswMul 2 1) 1 == decide (IsPINI (gadget 1 (iswMul 2 1)) 1)
#guard fastIsSNI (iswMul 2 2) 1 == decide (IsSNI (gadget 2 (iswMul 2 2)) 1)

end MaskingTest.FastCheck
