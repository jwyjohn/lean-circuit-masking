/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Gadgets.ModQ.Checker
import Masking.Gadgets.ModQ.B2A

/-!
# Checks of the security notions of the circuits over `ZMod q`

The compiler evaluates each check. A check is not a proof.

* The first checks use the decision procedure of the library (`decide`). They are usable for two
  shares only.
* The other checks use `MaskingTest.ModQ.check`. This checker evaluates the program once for
  each input and each random vector. The argument `dom` is the number of values of each input
  share: `dom = q` gives all elements of `ZMod q`, and `dom = 2` gives the bits `0` and `1`.
  For `dom = q` the checker decides exactly the notion of the library (`IsNI`, `IsSNI`) for the
  given order. For `dom = 2` it decides the notion for bit inputs only.

The module needs approximately 30 seconds.
-/

namespace MaskingTest.ModQ

open Masking

/-! ### The decision procedure of the library -/

#guard decide (IsSNI ((modRefresh 2 3).toGadget (modInterp 3)) 1)
#guard !decide (IsSNI ((modAdd 2 2).toGadget (modInterp 2)) 1)
#guard decide (IsNI ((b2aBit 2 3).toGadget (modInterp 3)) 1)
#guard !decide (IsSNI ((b2aBit 2 3).toGadget (modInterp 3)) 1)

-- The checker agrees with the decision procedure on these gadgets.
#guard holds (modRefresh 2 3) true 1
#guard !holds (modAdd 2 2) true 1
#guard holds (b2aBit 2 3) false 1
#guard !holds (b2aBit 2 3) true 1

/-! ### Building blocks (`modRefresh_isSNI`, `modMul_isSNI`) -/

#guard holds (modRefresh 3 3) true 2
#guard holds (modMul 2 3) true 1
#guard holds (modMul 2 4) true 1
#guard holds (modMul 3 3) true 2

/-! ### One bit (`b2aBit_isNI`, `secB2ABit_isSNI`) -/

-- Algorithm 6 is NI for each order, also above `n - 1`.
#guard holds (b2aBit 2 5) false 2
#guard holds (b2aBit 3 3) false 3
-- Algorithm 6 is not SNI when the input shares are arbitrary elements of `ZMod q`.
#guard !holds (b2aBit 2 5) true 1
#guard !holds (b2aBit 3 3) true 2
-- With bit inputs, Algorithm 6 passes the check of SNI for these parameters.
-- This is an observation by evaluation only.
#guard holds (b2aBit 2 3) true 1 (dom := 2)
#guard holds (b2aBit 2 5) true 1 (dom := 2)
#guard holds (b2aBit 3 3) true 2 (dom := 2)
-- Algorithm 5 is `(n - 1)`-SNI.
#guard holds (secB2ABit 2 3) true 1
#guard holds (secB2ABit 2 5) true 1
#guard holds (secB2ABit 3 3) true 2 (dom := 2)
-- The order `n - 1` is the largest order: two output shares of two shares give the secret.
#guard !holds (secB2ABit 2 3) true 2

/-! ### `k` bits (not proved in the library) -/

#guard holds (secB2A 2 2 3) true 1
#guard holds (secB2A 2 2 5) true 1 (dom := 2)
#guard holds (secB2A 2 3 3) true 1 (dom := 2)

end MaskingTest.ModQ
