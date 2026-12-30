/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.PinGrowth

/-! Compare the lower bound with each actual output depth. -/

namespace MaskingTest.Review.P2g

open Masking Masking.PINIConv

example : Heights.floor 2 1 = 9 ∧ List.ofFn (UnitDepth.profile (pairRecA2B 2 1)) = [12,11] := by
  decide +kernel

/-- The mask tree is ready before each output, including a position below the peak. -/
theorem ready_at_each {n : ℕ} (k : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    Nat.clog 2 (n-1) < UnitDepth.profile (pairRecA2B n k) i := by
  have h : Nat.clog 2 (n-1) ≤ n-1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n-1)).le
  have a := (Heights.floor_ge k hn).trans (Heights.output k (by omega : 0 < n) i)
  have b : n ≤ n * ksRounds k := by simpa using Nat.mul_le_mul_left n (one_le_ksRounds k)
  omega

end MaskingTest.Review.P2g
