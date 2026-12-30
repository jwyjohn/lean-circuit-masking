/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.MessageBound
import Masking.Explore.PINIMixed.IntervalCosts

/-! Check the independent high-bit changes for the A2B exchange. -/

namespace MaskingTest.PINIMixed.Address

private def flips (k : ℕ) (i j : Fin (2^(k-1)-1)) :=
  let x := BitVec.ofNat k (2^(k-1)-1)
  let b := BitVec.ofNat k (i.val+1)
  let r := BitVec.ofNat k (j.val+1)
  ((x+b) ^^^ b ^^^ (x+(b ^^^ r)) ^^^ (b ^^^ r)).msb

#guard [2,3,4,5,6].all fun k => decide (∀ i j, flips k i j = decide (i = j))
#guard (List.range 12).all fun k => (2^(k-1)-1 > k) == decide (4 ≤ k)

open Masking Masking.PINIMixed

#guard [2,3,4,8,32,64,84,85,128].all fun k =>
  min (robustA2B k).regCount (robustRecA2B 2 k).regCount == min (3*k) (36*ksRounds k)

end MaskingTest.PINIMixed.Address
