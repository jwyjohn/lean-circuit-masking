/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectPrice
import Masking.Explore.PINIConv.ExactDepth

/-!
# Depth and price checks on the built programs
-/

namespace Masking.PINIConv

private def depthGrid (n k : ℕ) :=
  let h := Nat.clog 2 n
  let r := ksRounds k
  let d := h * (r + 1)
  let b := if n < 2 then 0 else (Nat.clog 2 (n - 1) + 1) * (r + 1)
  [recA2B n k, xorRecA2B n k, piniRecA2B n k, sparseRecA2B n k, piniRecB2A n k].map
    (fun c => tableDepth c nonlinearCost) == [h * max (r + 1) (2 * r - 1), d, d, d, b]

#guard (List.range 6).all fun n => [0, 1, 3, 4, 9, 16].all (depthGrid n)

#guard (List.range 6).all fun n => [0, 1, 3, 4, 9, 16].all fun k =>
  let c := strongSparseA2B n k
  c.size == (piniRecA2B n k).size + Direct.pairCount n &&
    c.randCount == (sparseRecA2B n k).randCount + n * (n - 1) / 2

end Masking.PINIConv
