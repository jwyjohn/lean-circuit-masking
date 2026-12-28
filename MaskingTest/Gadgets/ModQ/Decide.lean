/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Gadgets.ModQ.B2AProgram

/-!
# Checks of the circuits over `ZMod q` with the decision procedure of the library

The compiler evaluates each check. A check is not a proof.

The decision procedure (`decide`) enumerates all sets of wires. It is usable for very small
circuits only. The module `MaskingTest.Gadgets.ModQ.Security` examines the same circuits with a
faster checker, and it must give the same answers.
-/

namespace MaskingTest.ModQ

open Masking

#guard decide (IsSNI ((modRefresh 2 3).toGadget (modInterp 3)) 1)
#guard !decide (IsSNI ((modAdd 2 2).toGadget (modInterp 2)) 1)
#guard decide (IsNI ((b2aBit 2 3).toGadget (modInterp 3)) 1)

-- With all elements of `ZMod q` as input shares, SNI of Algorithm 6 depends on the modulus: for two
-- shares and the order 1, the check fails for `q = 3`, and it passes for `q = 4`.
#guard !decide (IsSNI ((b2aBit 2 3).toGadget (modInterp 3)) 1)
#guard decide (IsSNI ((b2aBit 2 4).toGadget (modInterp 4)) 1)

end MaskingTest.ModQ
