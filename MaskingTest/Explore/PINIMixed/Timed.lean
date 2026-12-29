import Masking.Explore.PINIMixed.RobustRecA2B

open Masking Masking.PINIMixed

def timing (n k : ℕ) : IO Unit := do
  let t ← IO.monoMsNow
  let c := robustRecA2B n k
  IO.println (n,k,c.size,c.randCount,(← IO.monoMsNow)-t)
  let z := c.regCount
  IO.println (z,(← IO.monoMsNow)-t)

#eval timing 8 32
#eval timing 9 32
#eval timing 10 32
#eval timing 16 2
