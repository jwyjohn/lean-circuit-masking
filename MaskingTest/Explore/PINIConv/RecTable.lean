/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RefreshProgram
import Masking.Gadgets.Coron17.HighOrder

/-!
# Measured gate and tape counts

Each entry reads the size and random count of a built circuit.
-/

namespace Masking.PINIConv

private def costs (n k : ℕ) : List (ℕ × ℕ) :=
  [recA2B n k, ksCgvA2B n k, cgvA2B n k, recB2A n k, ksB2A n k, bczB2A n k, coronB2A n k,
   xorRecA2B n k, xorRecB2A n k].map
    fun c => (c.size, c.randCount)

#eval [32, 64].map fun k => (k, [2, 3, 4, 6, 8, 16].map fun n => (n, costs n k))

end Masking.PINIConv
