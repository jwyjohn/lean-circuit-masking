/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.StrongThirteen

/-! Kernel checks for the thirteen-gate first-order SNI A2B. -/

namespace Masking.PINILimits

open PINIConv PINIJoined

#guard strongThirteen.size == 13
#guard strongThirteen.randCount == 1

example : IsPINIA2B strongThirteen := strongThirteen_isPINIA2B

example : IsSNI (strongThirteen.toGadget (wordInterp 3)) 1 :=
  strongThirteen_isSNI

example : sniA2BGateComplexity 3 ≤ 13 :=
  sniA2BGateComplexity_three_le_thirteen

end Masking.PINILimits
