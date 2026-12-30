/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Thirteen
import Masking.Explore.PINILimits.Rows
import Masking.Explore.PINIConv.EvenA2B
import Masking.Explore.PINIConv.Price

/-! Arithmetic gates and the high bit of the second output at width three. -/

namespace Masking.PINILimits.RowChecks

open PINIConv A2BCostAlt

private def circuits (k : ℕ) : List (A2BCircuit k) :=
  [goubinA2B k, goubinA2BOneRand k, ksA2B k, evenA2B k, fast k, reuse k, cgvA2B 2 k,
   ksCgvA2B 2 k, recA2B 2 k, xorRecA2B 2 k, piniRecA2B 2 k, sparseRecA2B 2 k,
   strongSparseA2B 2 k]

#guard [0,1,2,3,4,5,8,16,32].all fun k =>
  (circuits k).all (fun c => c.countOps arithmetic == 0) &&
  (logA2B k).countOps arithmetic == 2
#guard thirteen.countOps arithmetic == 4

private def high (a b r : BitVec 3) :=
  ((thirteen.toGadget (wordInterp 3)).output (fun _ => ![a,b]) (fun _ => r) 0 1).getLsbD 2

#guard decide (∀ s t : BitVec 3, ∀ a a' : BitVec 2,
  high (a.setWidth 3) 2 s = high (a'.setWidth 3) 2 s →
  high (a.setWidth 3) 3 t = high (a'.setWidth 3) 3 t → a = a')

end Masking.PINILimits.RowChecks
