/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Security.MixedPINI.Wires

/-!
# The conversions with one random word, and the position of a refresh: checks by evaluation

The checks of the security notions are exhaustive for two shares and the order one.
The checks of the correctness for 8-bit and 32-bit words use pseudo-random inputs.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### The circuits -/

#guard MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2AOneRandBody 8)
#guard MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BOneRandBody 8)
#guard MaskedCircuit.buildOk 1 2 2 1 1 (addRefreshTwoBody 8)
-- For `k = 0` the two arithmetic to Boolean programs have 10 gates, not `5 * k + 5`.
#guard (goubinA2BOneRand 0).size == 10 && (goubinA2B 0).size == 10
#guard (goubinB2AOneRand 8).size == (goubinB2A 8).size
#guard (goubinB2AOneRand 8).randCount == (goubinB2A 8).randCount
#guard (goubinA2BOneRand 8).size == (goubinA2B 8).size
#guard (goubinA2BOneRand 8).randCount == (goubinA2B 8).randCount

/-! ### Correctness -/

#guard check1 (goubinB2AOneRand 8) xorL addL 100
#guard check1 (goubinB2AOneRand 32) xorL addL 100
#guard check1 (goubinA2BOneRand 8) addL xorL 100
#guard check1 (goubinA2BOneRand 32) addL xorL 20
#guard check1 (addRefreshTwo 8) addL addL 100

/-! ### Security for the order one -/

#guard sni1 (gadget 1 (goubinB2AOneRand 1)) && pini1 (gadget 1 (goubinB2AOneRand 1))
#guard sni1 (gadget 2 (goubinB2AOneRand 2)) && pini1 (gadget 2 (goubinB2AOneRand 2))
#guard sni1 (gadget 1 (goubinA2BOneRand 1)) && pini1 (gadget 1 (goubinA2BOneRand 1))
#guard sni1 (gadget 2 (goubinA2BOneRand 2)) && pini1 (gadget 2 (goubinA2BOneRand 2))
#guard sni1 (gadget 3 (goubinB2AOneRand 3))
#guard sni1 (gadget 3 (goubinA2BOneRand 3))
#guard sni1 (gadget 2 (addRefreshTwo 2))

/-! ### For two bits, a refresh of the output does not give 1-PINI -/

#guard !pini1 ((gadget 2 (addRefreshTwo 2)).comp (gadget 2 (goubinB2A 2)))
#guard !pini1 ((gadget 2 (refreshMasks 2 2)).comp (gadget 2 (goubinA2B 2)))

/-! ### For two bits, a refresh of the input gives 1-SNI -/

#guard sni1 ((gadget 2 (goubinB2A 2)).comp (gadget 2 (refreshMasks 2 2)))
#guard sni1 ((gadget 2 (goubinA2B 2)).comp (gadget 2 (addRefreshTwo 2)))

end MaskingTest
