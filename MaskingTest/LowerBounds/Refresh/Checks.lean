/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the refresh gadgets with three shares

The `#guard` checks are evaluations by the compiler. They are not proofs.

Use `lake build MaskingTest.LowerBounds.Refresh.Checks`.
The file `MaskingTest/LowerBounds/Refresh/Uniform.lean` has the checks of the uniform output
sharings and the instances of the lower bounds.
-/

namespace MaskingTest.LowerBounds.Refresh

open Masking Cslib.Circuits

/-! ### The refresh with three shares and two random words -/

#guard MaskedCircuit.buildOk 1 3 3 1 2 (refreshThreeBody 4)
#guard check1 (refreshThree 8) xorL xorL 20
#guard decide (Implements (gadget 1 (refreshThree 1)) (xorEncoding 3 1) (xorEncoding 3 1)
  (fun s => s))
#guard decide (IsSNI (gadget 1 (refreshThree 1)) 2)
-- The order `n - 1 = 2` is the largest possible order.
#guard !decide (IsSNI (gadget 1 (refreshThree 1)) 3)

/-! ### The refresh with three shares and one random word -/

#guard MaskedCircuit.buildOk 1 3 3 1 1 (oneRandRefreshBody 4)
#guard check1 (oneRandRefresh 8) xorL xorL 20
#guard decide (IsSNI (gadget 1 (oneRandRefresh 1)) 1)
#guard !decide (IsSNI (gadget 1 (oneRandRefresh 1)) 2)

end MaskingTest.LowerBounds.Refresh
