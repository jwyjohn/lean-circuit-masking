/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.RandomSpace

/-! Mixed differences at width five for two active shares. -/

namespace Masking.PINILimits.ColumnChecks

private def column (a b : BitVec 5) := ((a &&& b) >>> 1).setWidth 2

private def diff (a b : BitVec 5) : BitVec 5 × BitVec 2 :=
  (a ^^^ b ^^^ (a+b),column a b)

#guard [diff 1 1, diff 1 3, diff 1 7, diff 2 2, diff 4 4] ==
  [(2,0),(6,0),(14,0),(4,1),(8,2)]
#guard decide (∀ a : BitVec 5, (diff a a).1 = a + a)
#guard decide (∀ a b : BitVec 5, a + b - (a ^^^ b) = (a &&& b) + (a &&& b))

end Masking.PINILimits.ColumnChecks
