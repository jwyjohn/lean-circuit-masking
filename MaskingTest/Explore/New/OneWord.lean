/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.OneWord

/-!
# Exhaustive checks for the one-word SNI conversion
-/

namespace MaskingTest

open Masking

private def checkOneWord (k : ℕ) : Bool :=
  let c := oneWordB2A k
  let G := c.toGadget (wordInterp k)
  MaskedCircuit.buildOk 1 2 2 1 1 (oneWordB2ABody k) &&
    c.randCount == 1 && c.size == 7 && c.depth (fun _ => 1) == 4 &&
    decide (Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) id) &&
    decide (IsSNI G 1)

#guard checkOneWord 0
#guard checkOneWord 1
#guard checkOneWord 2

end MaskingTest
