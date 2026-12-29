/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Four
public import Masking.Explore.PINILimits.Refresh
public import Masking.Explore.PINIJoined.GateBounds

/-!
# Bounds on the PINI gate minima from width three

Use the circuit lower bounds on the two extended natural minima.
For A2B the shared-product upper bound transfers with two extra gates.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv

variable {k : ℕ}

/-- A two-share 1-PINI A2B needs at least five gates from width three. -/
theorem five_le_piniA2BGateComplexity (hk : 3 ≤ k) : 5 ≤ piniA2BGateComplexity k :=
  (PINIJoined.le_piniA2BGateComplexity_iff (b := 5)).mpr (five_le_size_of_isPINI_a2b hk)

/-- A two-share 1-PINI B2A needs at least five gates from width three. -/
theorem five_le_piniB2AGateComplexity (hk : 3 ≤ k) : 5 ≤ piniB2AGateComplexity k :=
  (PINIJoined.le_piniB2AGateComplexity_iff (b := 5)).mpr (five_le_size_of_isPINI_b2a hk)

/-- The shared-product probing bound transfers to PINI with two extra gates. -/
theorem piniA2BGateComplexity_le_reuse (hk : 3 ≤ k) :
    piniA2BGateComplexity k ≤ ↑(A2BCostAlt.Reuse.gates k + 2 : ℕ) := by
  have h := Joined.a2bGateComplexity_le_reuse k
  rw [ite_eq_right (show ¬ k ≤ 1 by omega)] at h
  refine (piniA2BGateComplexity_le_add_two k).trans ?_
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact add_le_add_left h _

/-- At width at least three, the shared-product and seven-gate circuits
give upper endpoints for the two minima. -/
theorem gate_intervals_five (hk : 3 ≤ k) :
    5 ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(A2BCostAlt.Reuse.gates k + 2 : ℕ) ∧
    5 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 :=
  ⟨five_le_piniA2BGateComplexity hk, piniA2BGateComplexity_le_reuse hk,
    five_le_piniB2AGateComplexity hk, piniB2AGateComplexity_le k⟩

end Masking.PINILimits
