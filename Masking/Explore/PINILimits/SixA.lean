/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.SixChecks

/-!
# Arithmetic input with one random word

Check all continuations of each representative first gate with Boolean output.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

private theorem clearA : fourAfter true 0 = true := by decide +kernel
private theorem doubleA : fourAfter true (add a a) = true := by decide +kernel
private theorem twiceA : fourAfter true (add r r) = true := by decide +kernel
private theorem plusA : fourAfter true (add a r) = true := by decide +kernel
private theorem minusA : fourAfter true (sub a r) = true := by decide +kernel
private theorem revA : fourAfter true (sub r a) = true := by decide +kernel
private theorem maskedA : fourAfter true (a ^^^ r) = true := by decide +kernel

/-- The A2B tests for the seven representatives. -/
theorem checked_a2b : firsts.all (fourAfter true) = true := by
  simp only [firsts, List.all_cons, List.all_nil, clearA, doubleA, twiceA, plusA, minusA, revA,
    maskedA]
  rfl

end Masking.PINILimits.Lanes
