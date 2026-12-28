/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Security.MixedPINI.Wires

/-!
# Which conversions of the library are PINI: checks by evaluation

The number of shares is two. The checks are exhaustive for the order one. For two shares, the order
one gives each order (`Masking.IsPINI.each_order`).
The checks agree with the theorems in `Masking/Security/MixedPINI/Conversions.lean` and
`Masking/Security/MixedPINI/OneRand.lean`.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### Goubin's conversions: 1-PINI for one bit, not 1-PINI for two and three bits -/

#guard pini1 (gadget 1 (goubinB2A 1))
#guard !pini1 (gadget 2 (goubinB2A 2))
#guard pini1 (gadget 1 (goubinA2B 1))
#guard !pini1 (gadget 2 (goubinA2B 2))
#guard !pini1 (gadget 3 (goubinB2A 3))
#guard !pini1 (gadget 3 (goubinA2B 3))

/-! ### The conversions that are 1-SNI -/

#guard pini1 (gadget 1 (goubinSNI 1))
#guard pini1 (gadget 2 (goubinSNI 2))
#guard pini1 (gadget 3 (goubinSNI 3))
#guard pini1 (gadget 1 (bczB2A 2 1))
#guard pini1 (gadget 2 (bczB2A 2 2))

/-! ### The library decision procedure gives the same result for one bit -/

#guard decide (IsPINI (gadget 1 (goubinB2A 1)) 1)
#guard decide (IsPINI (gadget 1 (goubinSNI 1)) 1)

end MaskingTest
