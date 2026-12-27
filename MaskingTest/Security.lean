/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the security notions on very small gadgets

Each check uses the decision procedure of a security notion. The procedure is exhaustive.
The checks agree with the theorem statements in `Masking.Gadgets`.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### Encodings -/

#guard decide ((xorEncoding 2 2).IsPrivate 1)
#guard !decide ((xorEncoding 2 2).IsPrivate 2)
#guard decide ((addEncoding 3 (BitVec 1)).IsPrivate 2)
#guard !decide ((addEncoding 3 (BitVec 1)).IsPrivate 3)

/-! ### The first-order AND gadget with domain-oriented masking -/

#guard decide (Implements (domAnd.toGadget boolInterp) (boolEncoding 2) (boolEncoding 2)
  (fun s _ => s 0 && s 1))
#guard decide (IsSNI (domAnd.toGadget boolInterp) 1)
#guard decide (IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) 1)
#guard !decide (IsPINI (domAnd.toGadget boolInterp) 1)
#guard !decide (IsSNI (domAnd.toGadget boolInterp) 2)

/-! ### Goubin's conversions -/

#guard decide (Implements (gadget 2 (goubinB2A 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
  (fun s => s))
#guard decide (IsProbingSecure (gadget 2 (goubinB2A 2)) (xorEncoding 2 2) 1)
-- For one bit, the subtraction is the XOR. Thus the gadget is NI for one bit only.
#guard decide (IsNI (gadget 1 (goubinB2A 1)) 1)
#guard !decide (IsNI (gadget 2 (goubinB2A 2)) 1)
#guard decide (Implements (gadget 2 (goubinA2B 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
  (fun s => s))
#guard decide (IsProbingSecure (gadget 2 (goubinA2B 2)) (addEncoding 2 (BitVec 2)) 1)
#guard decide (IsSNI (gadget 2 (goubinSNI 2)) 1)

/-! ### Share-wise XOR -/

#guard decide (IsNI (gadget 1 (xorGadget 2 1)) 2)
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 2)
#guard !decide (IsSNI (gadget 1 (xorGadget 2 1)) 1)

/-! ### The high-order conversion with two shares -/

#guard decide (IsSNI (gadget 2 (bczB2A 2 2)) 1)
#guard !decide (IsSNI (gadget 2 (bczB2A 2 2)) 2)

end MaskingTest
