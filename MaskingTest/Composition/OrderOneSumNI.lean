/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Composition.OrderOne

/-!
# Exhaustive check of `(x ⊕ y) * (x ⊕ z)` for the order one: NI

This file is not a part of the default build.
Use `lake build MaskingTest.Composition.OrderOneSumNI`.

The file has one positive check: `NI1` for `sumProduct`, with two shares of one bit. It has no
negative check and no check of PINI.
-/

namespace MaskingTest.Composition

open Masking Masking.Network

-- The network is NI, although it does not have the condition `SingleUse`.
#guard decide (NI1 (sumProduct 2 1).toGadget)

end MaskingTest.Composition
