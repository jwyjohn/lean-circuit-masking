/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import Masking.Gadgets.Coron17.Program

/-!
# Checks of the security notions of the conversion of Coron (CHES 2017) for two shares

The words have two bits. Each check looks at all the inputs and all the random values.
-/

namespace MaskingTest.Coron17

open Masking Cslib.Circuits

#guard decide (Implements (gadget 2 (coronB2A 2 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
  (fun s => s))
#guard decide (IsSNI (gadget 2 (coronB2A 2 2)) 1)
#guard !decide (IsSNI (gadget 2 (coronB2A 2 2)) 2)

end MaskingTest.Coron17
