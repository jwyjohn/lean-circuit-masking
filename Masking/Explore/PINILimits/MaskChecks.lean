/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskTable
import Mathlib.Tactic.FinCases

/-!
# Four further gates after two XOR masks

Split the first choices into six blocks. Each check uses kernel reduction.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

private def part (i : ℕ) := (((step start).eraseDups.drop (6 * i)).take 6)

private def block (d : Bool) (i : ℕ) :=
  (part i).all fun x => checkMore d 1 (x :: start)

private theorem b0 : block false 0 = true := by decide +kernel
private theorem b1 : block false 1 = true := by decide +kernel
private theorem b2 : block false 2 = true := by decide +kernel
private theorem b3 : block false 3 = true := by decide +kernel
private theorem b4 : block false 4 = true := by decide +kernel
private theorem b5 : block false 5 = true := by decide +kernel

private theorem a0 : block true 0 = true := by decide +kernel
private theorem a1 : block true 1 = true := by decide +kernel
private theorem a2 : block true 2 = true := by decide +kernel
private theorem a3 : block true 3 = true := by decide +kernel
private theorem a4 : block true 4 = true := by decide +kernel
private theorem a5 : block true 5 = true := by decide +kernel

/-- Every first choice appears in a checked block. -/
theorem masks_checked (d : Bool) : checkMore d 2 start = true := by
  have e : (step start).eraseDups =
      part 0 ++ part 1 ++ part 2 ++ part 3 ++ part 4 ++ part 5 := by decide +kernel
  rw [checkMore, e]
  simp only [List.all_append, Bool.and_eq_true]
  cases d
  · exact ⟨⟨⟨⟨⟨b0,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩
  · exact ⟨⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩

end Masking.PINILimits.Lanes
