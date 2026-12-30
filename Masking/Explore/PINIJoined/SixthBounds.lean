/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.DecodePaths
public import Masking.Explore.PINIJoined.SeedBounds
public import Masking.Explore.PINIJoined.RegisteredRanges

/-!
# Ratios for the joined intervals

The interval endpoints in the sixth pass give direct ratio statements.
The result keeps the least attainable value existential, as in
`CostRange.ratio`.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIModQ PINIMixed

/-- Ratios of the four two-share gate intervals at positive widths. -/
theorem seed_ratio_bounds (k : ℕ) (hk : 3 ≤ k) :
    CostRange.ratio (CostRange (twoGates (IsPINIA2B (k := k))) 5 (seedUpper false k)) (by omega) ∧
    CostRange.ratio (CostRange (twoGates (IsPINIB2A (k := k))) 5 7) (by omega) ∧
    CostRange.ratio (CostRange (twoGates (IsSNIA2B (k := k))) 5 (seedUpper true k)) (by omega) ∧
    CostRange.ratio (CostRange (twoGates (IsSNIB2A (k := k))) 5 7) (by omega) := by
  have h := (seed_two_share_costs k).1
  rw [ite_eq_right (by omega)] at h
  exact ⟨CostRange.ratio h.1 (by omega), CostRange.ratio h.2.1 (by omega),
    CostRange.ratio h.2.2.1 (by omega), CostRange.ratio h.2.2.2 (by omega)⟩

/-- Ratios for the registered gate-independent register and depth intervals. -/
theorem register_ratio_bounds (n k t : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    let a := regCosts n k t (addEncoding n (BitVec k)) (xorEncoding n k)
    let b := regCosts n k t (xorEncoding n k) (addEncoding n (BitVec k))
    CostRange.ratio (CostRange (a (·.regCount)) n (bestRegsA n k)) (by omega) ∧
    CostRange.ratio (CostRange (b (·.regCount)) n (bestRegsB n k)) (by omega) ∧
    CostRange.ratio (CostRange (a (·.depth regCost)) 1 (bestDepthA n k)) (by omega) ∧
    CostRange.ratio (CostRange (b (·.depth regCost)) 1 (bestDepthB n k)) (by omega) := by
  have h := register_ranges hn hk ht
  dsimp at h
  exact ⟨CostRange.ratio h.1 (by omega), CostRange.ratio h.2.1 (by omega),
    CostRange.ratio h.2.2.1 (by omega), CostRange.ratio h.2.2.2 (by omega)⟩

end Masking.PINIJoined
