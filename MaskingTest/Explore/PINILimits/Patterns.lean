/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.PairProduct
import Masking.Explore.PINILimits.OneCount
import Masking.Explore.PINILimits.Cycle

/-! Pattern support and exact auxiliary capacities on the small circuits. -/

namespace Masking.PINILimits

open PortCount

#guard (patterns thirteen).card == 1
#guard (patterns strongThree).card == 2

example : patternLower cycleTwo ≤ cycleTwo.randCount ∧
    2 + patternLower cycleTwo ≤ cycleTwo.countOps binary :=
  pattern_bounds cycleTwo (by decide) cycleTwo_wellFormed
    (.inr cycleTwo_implements_b2a) cycleTwo_isPINI

example : PairProduct ((cycleThree true).toGadget (wordInterp 3)) 2 :=
  (cycle_product_limit true).1.1

example : ¬ PairProduct ((cycleFour false).toGadget (wordInterp 4)) 3 :=
  (cycle_product_limit false).2.2

example : PrefixTape.Extends ((cycleThree true).toGadget (wordInterp 3)) := by
  apply (PrefixTape.extends_iff cycleThree_implements_a2b (cycleThree_isPINI true)).mpr
  exact (PairProduct.iff_table (G := (cycleThree true).toGadget (wordInterp 3))
    (.inl cycleThree_implements_a2b) (by decide) (by decide : 2 ≤ 3)
    (cycleThree_isPINI true)).mp (cycle_product_limit true).1.1

example : ¬ PrefixTape.Extends ((cycleFour true).toGadget (wordInterp 4)) := by
  intro h
  have e := (PrefixTape.Extends.quadratic (cycleFour true) (by decide) h).1
  rw [cycleFour_randCount] at e
  exact (by decide : ¬ 2*3/2 - 2*3/2/4 ≤ 2) e

end Masking.PINILimits
