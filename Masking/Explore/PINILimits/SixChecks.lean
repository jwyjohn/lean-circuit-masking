/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskTable

/-!
# One random word without a mask requirement

The first gate has twelve distinct codes after the test `possible`. Two are invariant under
exchange of the inputs and five pairs are exchanged.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

/-- Test all further choices for a fixed first value. -/
def fourAfter (d : Bool) (x : ℕ) := checkMore d 2 [x, a, b, r]

private theorem zero : fourAfter false 0 = true := by decide +kernel
private theorem double : fourAfter false (add a a) = true := by decide +kernel
private theorem twice : fourAfter false (add r r) = true := by decide +kernel
private theorem plus : fourAfter false (add a r) = true := by decide +kernel
private theorem minus : fourAfter false (sub a r) = true := by decide +kernel
private theorem rev : fourAfter false (sub r a) = true := by decide +kernel
private theorem masked : fourAfter false (a ^^^ r) = true := by decide +kernel

/-- Seven representatives of the first codes that pass `possible`, up to input exchange. -/
def firsts := [0, add a a, add r r, add a r, sub a r, sub r a, a ^^^ r]

/-- The B2A tests for the seven representatives. -/
theorem checked_b2a : firsts.all (fourAfter false) = true := by
  simp only [firsts, List.all_cons, List.all_nil, zero, double, twice, plus, minus, rev, masked]
  rfl

end Masking.PINILimits.Lanes
