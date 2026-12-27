/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.ShortMask

/-!
# Exhaustive checks with a random word one bit shorter than the data
-/

namespace MaskingTest

open Masking

private def checkShortMask (d : ℕ) : Bool :=
  let k := d + 2
  let G := shortMaskB2A d
  MaskedCircuit.buildOk 1 2 2 1 1 (shortMaskB2ABody d) &&
    (shortMaskB2ACircuit d).size == 9 &&
    decide (∀ x r, G.output x r 0 = ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1]) &&
    decide (Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) id) &&
    decide (IsProbingSecure G (xorEncoding 2 k) 1)

#guard checkShortMask 0
#guard checkShortMask 1

end MaskingTest
