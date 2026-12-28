/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Gadgets.ModQ.Checker
import Masking.Gadgets.ModQ.B2A

/-!
# Checks of the security notions of the circuits over `ZMod q`

The compiler evaluates each check. A check is not a proof.

The checks use `MaskingTest.ModQ.check`. This checker evaluates the program once for each input and
each random vector. The argument `dom` is the number of values of each input share: `dom = q` gives
all elements of `ZMod q`, and `dom = 2` gives the bits `0` and `1`.
Under the premises of the module `MaskingTest.Gadgets.ModQ.Checker`, the checker with `dom = q`
examines the notion of the library (`IsNI`, `IsSNI`) for the given order. With `dom = 2` it
examines the notion for bit inputs only. There is no proof of the checker.

The module `MaskingTest.Gadgets.ModQ.Decide` has the checks with the decision procedure of the
library. The module of this file needs less than one minute.
-/

namespace MaskingTest.ModQ

open Masking

/-! ### The comparison with the decision procedure of the library

These are the five checks of `MaskingTest.Gadgets.ModQ.Decide`, with the same answers. -/

#guard holds (modRefresh 2 3) true 1
#guard fails (modAdd 2 2) true 1
#guard holds (b2aBit 2 3) false 1
#guard fails (b2aBit 2 3) true 1
#guard holds (b2aBit 2 4) true 1

-- The checker refuses a circuit without output shares and an empty domain.
#guard !holds (secB2A 2 0 3) true 1 && !fails (secB2A 2 0 3) true 1
#guard !holds (modAdd 2 2) true 1 (dom := 0) && !fails (modAdd 2 2) true 1 (dom := 0)

/-! ### Building blocks (`modRefresh_isSNI`, `modMul_isSNI`) -/

#guard holds (modRefresh 3 3) true 2
#guard holds (modMul 2 3) true 1
#guard holds (modMul 2 4) true 1
#guard holds (modMul 3 3) true 2

/-! ### One bit (`b2aBit_isNI`, `secB2ABit_isSNI`) -/

-- Algorithm 6 is NI for each order. For `n` shares, the probe sets with `n` or more wires add no
-- restriction, because the simulation can use all shares.
#guard holds (b2aBit 2 5) false 2
#guard holds (b2aBit 3 3) false 3
-- With all elements of `ZMod q` as input shares, Algorithm 6 does not have SNI for the parameters
-- `(n, q, t) = (2, 3, 1)` (above), `(2, 5, 1)` and `(3, 3, 2)`. This is not true for each modulus:
-- for `(2, 4, 1)` the check of SNI passes (above).
#guard fails (b2aBit 2 5) true 1
#guard fails (b2aBit 3 3) true 2
-- With bit inputs, Algorithm 6 passes the check of SNI for these parameters.
-- This is an observation by evaluation only.
#guard holds (b2aBit 2 3) true 1 (dom := 2)
#guard holds (b2aBit 2 5) true 1 (dom := 2)
#guard holds (b2aBit 3 3) true 2 (dom := 2)
-- Algorithm 5 is `(n - 1)`-SNI.
#guard holds (secB2ABit 2 3) true 1
#guard holds (secB2ABit 2 5) true 1
#guard holds (secB2ABit 3 3) true 2 (dom := 2)
-- For `n ≥ 1` and `q ≥ 2`, the order `n - 1` is the largest order: all output shares together give
-- the secret. For `q = 1` each value is zero, and each order is possible.
#guard fails (secB2ABit 2 3) true 2
#guard holds (secB2ABit 2 1) true 2

/-! ### `k` bits (`secB2A_isSNI`) -/

#guard holds (secB2A 2 2 3) true 1
#guard holds (secB2A 2 2 5) true 1 (dom := 2)
#guard holds (secB2A 2 3 3) true 1 (dom := 2)

end MaskingTest.ModQ
