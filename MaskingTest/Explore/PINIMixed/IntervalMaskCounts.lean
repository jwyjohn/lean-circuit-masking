/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A

/-! Compare program counts with the resource formulas. -/

namespace MaskingTest.PINIMixed.IntervalMaskCounts
open Masking Masking.PINIMixed

private def counts (n k : ℕ) : ℕ × ℕ × ℕ :=
  let c := robustRecB2A n k
  (c.size, c.regCount, c.randCount)

private def formula (n k : ℕ) :=
  (intervalMaskGates n k, intervalMaskRegs n k, intervalMaskWords n k)

#guard [0,1,2,8,32,64].all fun k =>
  let j := ksRounds k
  counts 0 k == (0,0,0) && counts 1 k == (17*j+6,10*j+3,0)

#eval [32,64].map fun k => [2,3,4,8].map fun n => counts n k

#eval [32,64].map fun k =>
  (formula 16 k, maskDepth 16 k, intervalGates 16 k, intervalRegs 16 k,
    intervalWords 16 k, treeDepth 16 k)

end MaskingTest.PINIMixed.IntervalMaskCounts
