import Masking.Explore.PINILimits.Carry

/-! Check the three-share B2A with two random words at width three. -/

open Masking Masking.PINILimits

#eval (cycleThree false).size
#guard MaskedCircuit.buildOk 1 3 3 1 2 (Carry.body false)
#guard decide (Implements ((cycleThree false).toGadget (wordInterp 3)) (xorEncoding 3 3)
  (addEncoding 3 (BitVec 3)) fun s => s)
#guard fastIsPINI (cycleThree false) 2
