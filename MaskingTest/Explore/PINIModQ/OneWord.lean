/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.OneWord
import Masking.Tools.FastCheck.Circuit

/-! Exhaust the raw inputs and common mask at small widths. -/

namespace MaskingTest.Explore.PINIModQ.OneWord
open Masking Masking.PINIModQ Masking.PINIMixed

private def check (k q : ℕ) : Bool :=
  let c := oneRandRobustA2BQ k q
  let output (x y r : BitVec k) :=
    let z := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
      (fun _ => ![x,y]) (fun _ => r)
    let s := BitVec.ofNat k ((x.toNat + y.toNat) % q)
    z.read (c.out 0 0) == s ^^^ r && z.read (c.out 0 1) == r
  (c.size,c.regCount,c.randCount) == (2^k*(Lookup.cost k+12)+2,2*2^k+3,1) &&
    decide (∀ x y r, output x y r)

#guard [1,2,3,4].all (check 2)
#guard [3,5,8].all (check 3)
#guard (oneRandRobustA2BQ 2 3).depth regCost == 2
#guard ∀ x y : BitVec 3, x.toNat < 2 → y.toNat < 2 →
  (x ^^^ y).toNat = (x.toNat + y.toNat) % 2

end MaskingTest.Explore.PINIModQ.OneWord
