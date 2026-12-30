/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecA2B

open Masking Masking.PINIMixed

/-- Measure the count queries in cumulative milliseconds from the same start. -/
def timing (n k : ℕ) : IO Unit := do
  let t ← IO.monoMsNow
  let c := robustRecA2B n k
  IO.println (n,k,c.size,c.randCount,(← IO.monoMsNow)-t)
  let z := c.regCount
  IO.println ("Registers",z,"Cumulative elapsed time in ms",(← IO.monoMsNow)-t)

#eval timing 3 32
#eval timing 4 32
#eval timing 5 32
#eval timing 6 2
