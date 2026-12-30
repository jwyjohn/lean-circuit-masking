/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.PrefixTrees
import Masking.Explore.PINILimits.Cycle
import Masking.Explore.PINILimits.TailCounts

/-! At three shares and width two a prefix extension needs two tapes per output. -/

namespace Masking.PINILimits

open PrefixTape PINIConv

example : ¬ Extends (n := 2) (cycleTwo.toGadget (wordInterp 2)) := by
  intro he
  have h := (he.quadratic cycleTwo (by decide)).1
  rw [cycleTwo_randCount] at h
  exact (by decide : ¬ 2*3/2 - 2*3/2/2 ≤ 1) h

example : Extends (triangular 2 2) := (triangular_stores 2 2).extends

example : Extends ((piniRecA2B 3 2).toGadget (wordInterp 2)) ∧
    ¬ StoresPrefixes ((piniRecA2B 3 2).toGadget (wordInterp 2)) :=
  strict (n := 2) (k := 2) (by decide) (by decide) _ (by simp)

example : 7 ≤ (pairRecA2B 5 3).randCount :=
  ((pair 4 3).1.quadratic _ (by decide)).1

example : 2*(2+1) ≤ 4*(strongPairA2B (2+1) 2).size :=
  (WithinSize.bounds (strongPairA2B (2+1) 2) (by decide) (strongPair 2 2)).2

end Masking.PINILimits
