/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Conversion
import Masking.Explore.PINIConv.KSBounds

/-!
# Closed counts and the price of reduction
-/

namespace Masking.PINIModQ

open PINIConv

private def checkConversionCosts (n k : ℕ) : Bool :=
  let c := a2bQ n k 3
  let b := ksCgvA2B n k
  let r := ksRounds k
  let p := n * (n - 1) / 2
  let step := 16 * n ^ 2 + 5 * n + 1 + (r - 1) * (2 * (7 * n ^ 2 - 2 * n))
  let extra := 10 * n ^ 2 + 2 * n + (r - 1) * (5 * n ^ 2 - n)
  c.size == (n - 1) * step + 1 &&
    c.randCount == (n - 1) * (n + 6 * r * p) &&
    c.size == b.size + (n - 1) * extra &&
    c.randCount == b.randCount + (n - 1) * ((3 * r + 1) * p) &&
    decide (c.size ≤ 22 * n ^ 3 * r + 1) &&
    decide (c.randCount ≤ 4 * n ^ 3 * r)

#guard (List.range 5).all fun n => [0, 1, 2, 3, 4, 5, 8, 13].all (checkConversionCosts n)

end Masking.PINIModQ
