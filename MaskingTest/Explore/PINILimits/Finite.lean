/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.MaskTable

/-! Check one-word programs at width three with XOR, addition and subtraction. -/

namespace Masking.PINILimits.Lanes

#guard (step start).eraseDups.length == 36
#guard checkMore true 2 start
#guard checkMore false 2 start
#guard (step [a,b,r]).eraseDups.length == 12
#guard checkMore false 3 [a,b,r]
#guard checkMore true 3 [a,b,r]

end Masking.PINILimits.Lanes
