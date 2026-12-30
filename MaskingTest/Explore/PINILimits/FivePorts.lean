/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/

import Masking.Explore.PINILimits.Six
import Masking.Explore.PINILimits.Gates

/-! Check the boundary cases for port counts and the diagonal test. -/

namespace Masking.PINILimits

open PINIConv

#guard (goubinB2AOneRand 3).size == 7
#guard (goubinB2AOneRand 3).countOps outsideBinary == 0
#guard (goubinA2BOneRand 3).size == 20
#guard (b2aTwoBit.circuit 2).size == 4
#guard (a2bTwoBit.circuit 2).size == 4

private def mix (a b r s : BitVec 3) := (a ^^^ r) ^^^ (b ^^^ s)

#guard ∀ a b : BitVec 3, Function.Bijective (mix a b 0)
#guard ∀ t : BitVec 3, mix 1 0 t t ≠ 0 ∧ mix 0 1 t t ≠ 0

end Masking.PINILimits
