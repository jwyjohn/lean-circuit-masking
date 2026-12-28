/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Agreement with the security checks in MaskingTest.Security

The compiler evaluates both sides of each equality.
-/

namespace MaskingTest.FastCheck

open Masking

#guard fastIsSNI domAnd 1 == decide (IsSNI (domAnd.toGadget boolInterp) 1)
#guard fastIsProbingSecure domAnd (boolEncoding 2) 1 ==
  decide (IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) 1)
#guard fastIsPINI domAnd 1 == decide (IsPINI (domAnd.toGadget boolInterp) 1)
#guard fastIsSNI domAnd 2 == decide (IsSNI (domAnd.toGadget boolInterp) 2)

#guard fastIsProbingSecure (goubinB2A 2) (xorEncoding 2 2) 1 ==
  decide (IsProbingSecure (gadget 2 (goubinB2A 2)) (xorEncoding 2 2) 1)
#guard fastIsNI (goubinB2A 1) 1 == decide (IsNI (gadget 1 (goubinB2A 1)) 1)
#guard fastIsNI (goubinB2A 2) 1 == decide (IsNI (gadget 2 (goubinB2A 2)) 1)
#guard fastIsProbingSecure (goubinA2B 2) (addEncoding 2 (BitVec 2)) 1 ==
  decide (IsProbingSecure (gadget 2 (goubinA2B 2)) (addEncoding 2 (BitVec 2)) 1)
#guard fastIsSNI (goubinSNI 2) 1 == decide (IsSNI (gadget 2 (goubinSNI 2)) 1)

#guard fastIsNI (xorGadget 2 1) 2 == decide (IsNI (gadget 1 (xorGadget 2 1)) 2)
#guard fastIsPINI (xorGadget 2 1) 2 == decide (IsPINI (gadget 1 (xorGadget 2 1)) 2)
#guard fastIsSNI (xorGadget 2 1) 1 == decide (IsSNI (gadget 1 (xorGadget 2 1)) 1)

#guard fastIsSNI (bczB2A 2 2) 1 == decide (IsSNI (gadget 2 (bczB2A 2 2)) 1)
#guard fastIsSNI (bczB2A 2 2) 2 == decide (IsSNI (gadget 2 (bczB2A 2 2)) 2)

end MaskingTest.FastCheck
