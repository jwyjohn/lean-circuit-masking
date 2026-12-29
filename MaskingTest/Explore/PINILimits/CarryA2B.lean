import Masking.Explore.PINILimits.Carry

/-! Check the three-share A2B with two random words at width three. -/

open Masking Masking.PINILimits

#eval (cycleThree true).size
#guard MaskedCircuit.buildOk 1 3 3 1 2 (Carry.body true)
#guard decide (Implements ((cycleThree true).toGadget (wordInterp 3)) (addEncoding 3 (BitVec 3))
  (xorEncoding 3 3) fun s => s)
#guard fastIsPINI (cycleThree true) 2
