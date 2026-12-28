/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Composition.OrderOne

/-!
# Exhaustive check of `(x ⊕ y) * (x ⊕ z)` for the order one: PINI

This file is not a part of the default build.
Use `lake build MaskingTest.Composition.OrderOneSumPINI`.

The file has one positive check: `PINI1` for `sumProductPINI`, with two shares of one bit. It has no
negative check and no check of NI.
-/

namespace MaskingTest.Composition

open Masking Masking.Network

#guard decide (PINI1 (sumProductPINI 2 1).toGadget)

end MaskingTest.Composition
