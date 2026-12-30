import Masking.Explore.PINILimits.OverflowProof

/-! Count the two tail outputs after removing the input shares by XOR. -/

namespace MaskingTest.PINILimits.TailCounts

open Masking Masking.PINILimits

private abbrev W := BitVec 4

private def histogram (d : Bool) (x : Fin 3 → W) : Array Nat := Id.run do
  let mut h := Array.replicate 256 0
  for a in List.finRange 16 do
    for b in List.finRange 16 do
      let y := ((cycleFour d).toGadget (wordInterp 4)).output (fun _ => x)
        ![BitVec.ofFin a,BitVec.ofFin b] 0
      let j := (y 1 ^^^ x 1).toNat * 16 + (y 2 ^^^ x 2).toNat
      h := h.modify j (· + 1)
  return h

#guard [false,true].all fun d =>
  let h := histogram d 0
  h == histogram d ![15,7,3] && h == histogram d ![3,6,1] &&
    h.all (· ≤ 4) && h[0]! + h[1]! + h[16]! + h[17]! == 4

end MaskingTest.PINILimits.TailCounts
