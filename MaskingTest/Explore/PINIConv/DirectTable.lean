/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectB2ACost
import Masking.Explore.PINIConv.SparseA2B
import Masking.Explore.PINIConv.Table
import Masking.Tools.FastCheck.Decide

/-!
# Measured costs of the direct and balanced conversions

The last A2B column counts a single output refresh.
-/

namespace Masking.PINIConv

private def strong (n k : ℕ) :=
  thenRefresh (sparseRecA2B n k) (sparseRecA2B_interfaces n k).1

#guard [0, 1, 2].all fun n => [0, 1, 2].all fun k =>
  (FastCheck.wordSupport (strong n k)).sni (n - 1)

#guard (List.range 10).all fun n => [0, 1, 2, 4, 8, 9, 16, 32].all fun k =>
  let b := piniRecB2A n k
  let s := strong n k
  let x := xorRecA2B n k
  s.size == (sparseRecA2B n k).size + n * (n - 1) &&
  ((s.size < x.size) == (2 ≤ n)) && ((s.randCount < x.randCount) == (3 ≤ n)) &&
  b.size + Direct.gateGain n k == (xorRecB2A n k).size &&
  b.randCount + Direct.tapeGain n k == (recB2A n k).randCount

private def costs (n k : ℕ) : List (ℕ × ℕ) :=
  [recA2B n k, xorRecA2B n k, piniRecA2B n k, sparseRecA2B n k, strong n k,
    recB2A n k, xorRecB2A n k, piniRecB2A n k].map fun c => (c.size, c.randCount)

#eval [32, 64].map fun k => (k, [2, 3, 4, 6, 8, 16].map fun n => (n, costs n k))

end Masking.PINIConv
