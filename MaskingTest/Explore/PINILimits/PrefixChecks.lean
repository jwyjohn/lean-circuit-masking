/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Words
import Masking.Explore.PINIConv.DirectB2ACost

/-! Prefix differences and the random word counts of the direct circuits. -/

namespace Masking.PINILimits.PrefixChecks

open PINIConv

private def partialSum (x : Fin 4 → BitVec 3) (l : ℕ) :=
  ∑ i, if i.val ≤ l then x i else 0

private def delta (a b : Fin 4 → BitVec 3) (j : ℕ) :=
  partialSum a j ^^^ partialSum b j ^^^ partialSum (a+b) j

#guard decide (∀ i j l : Fin 4, i < j → ∀ w : BitVec 3,
  delta (Pi.single i w) (Pi.single j w) l = if j ≤ l then w+w else 0)
#guard [3,4,5,6,7,8].all fun n => [2,3,4,8,32].all fun k =>
  (piniRecA2B n k).randCount < a2bWords n k
#guard (piniRecB2A 8 32).randCount == 947 && b2aWords 8 32 == 374
#guard (piniRecB2A 8 2).randCount < b2aWords 8 2

-- Evaluate the proved cost functions without constructing the gate lists.
private def row (s k : ℕ) :=
  ((s-1) * (k-1), s-1 - (s-1) / k, piniRecB2ARand s k, piniRecA2BRand s k)

#guard [row 3 2, row 3 3, row 3 4, row 3 32, row 4 32, row 8 2, row 8 32, row 16 32] ==
  [(2,1,14,12), (4,2,14,12), (6,2,26,24), (62,2,62,60), (93,3,156,120),
   (7,4,215,132), (217,7,947,660), (465,15,4662,3120)]

end Masking.PINILimits.PrefixChecks
