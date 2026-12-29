/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecA2B
import Masking.Explore.PINIConv.RefreshConversions

/-! Read program lengths, marks and declared tape lengths. -/

namespace MaskingTest.PINIMixed.IntervalCounts
open Masking Masking.PINIMixed Masking.PINIConv

/-- Read all three counts directly from a circuit. -/
def counts (n k : ℕ) : ℕ × ℕ × ℕ :=
  let c := robustRecA2B n k
  (c.size,c.regCount,c.randCount)

#eval [32,64].map fun k => [2,3,4,8].map fun n => counts n k

#guard (List.range 7).all fun n => [0,2,4,6].all fun k =>
  let (g,q,w) := counts n k
  let b := recA2B n k
  let a := xorRecA2B n k
  (g,q,w) == (intervalGates n k,intervalRegs n k,intervalWords n k) &&
    (a.size + q < g) == decide (2 ≤ n) && (b.size + q < g) == decide (2 ≤ n) &&
    (w < a.randCount) == decide (2 ≤ n) && (w < b.randCount) == decide (2 ≤ n)

end MaskingTest.PINIMixed.IntervalCounts
