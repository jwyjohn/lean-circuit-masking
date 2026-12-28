/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Gadgets.CGV14.OneProbe
import Masking.Gadgets.CGV14.Program

/-!
# Security of the CGV14 conversion with two shares by evaluation

These checks use compiled evaluation. They are not proofs.
-/

namespace MaskingTest.CGV14

open Masking

/-! The conversion is 1-SNI. -/

#guard ni1 (cgvA2B 2 2)
#guard outputs1 (cgvA2B 2 2)

end MaskingTest.CGV14
