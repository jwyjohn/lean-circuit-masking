/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.TwoBits
import Mathlib.Tactic.FinCases

/-!
# Three-bit tests for the gate bound

The second row adds one to the secret in the input group.
One output in the first row is one. The other output applies one binary
operation to a row value and a column value. No choice of the second row
and the common column values satisfies both decoding equations.
-/

@[expose] public section

namespace Masking.PINILimits.ThreeBits

open TwoBits

variable {k : ℕ}

/-- Decoding commutes with restriction to the low three bits. -/
theorem join_low (hk : 3 ≤ k) (d : Bool) (x y : BitVec k) :
    (join d x y).setWidth 3 = join d (x.setWidth 3) (y.setWidth 3) := by
  cases d <;> simp [join, BitVec.setWidth_add _ _ hk]

/-- Each binary operation commutes with restriction to the low three bits. -/
theorem run_low (hk : 3 ≤ k) (o : Bin) (x y : BitVec k) :
    (run o x y).setWidth 3 = run o (x.setWidth 3) (y.setWidth 3) := by
  have sub (a b : BitVec k) : (a - b).setWidth 3 = a.setWidth 3 - b.setWidth 3 := by
    rw [eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ hk, sub_add_cancel]
  fin_cases o <;> simp [run, sub, BitVec.setWidth_add _ _ hk]

/-- Lifting a three-bit value preserves its low bits. -/
theorem lift_low (hk : 3 ≤ k) (x : BitVec 3) : (x.setWidth k).setWidth 3 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_eq]

/-- The two rows share the same value in each column. -/
abbrev Rows (d : Bool) (o : Bin) (x x' v : BitVec 3) :=
  ∀ z, ∃ y, join d (run o x y) 1 = z ∧
    join d (run o x' y) v = join (!d) z 1

/-- An output equal to one in a row rules out a last binary gate
with independent row and column arguments. -/
theorem no_rows (d : Bool) (o : Bin) : ∀ x x' v, ¬ Rows d o x x' v := by
  cases d <;> fin_cases o <;> decide +kernel

end Masking.PINILimits.ThreeBits
