/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Cycle
import Masking.Explore.PINILimits.Carry
import Masking.Explore.PINILimits.Gates
import Masking.Explore.PINILimits.ShiftSeed

/-! Count binary gates in conversions at small share counts. -/

namespace Masking.PINILimits

private def check {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1)) :=
  decide (n + (n - n/k) ≤ c.countOps (fun o => decide ((wordSignature k).Arity o = 2)))

#guard check (a2bTwoBit.circuit 2)
#guard check (b2aTwoBit.circuit 2)
#guard check (shiftSeed 4)
#guard check cycleTwo
#guard check (cycleThree false)
#guard check (cycleThree true)

end Masking.PINILimits
