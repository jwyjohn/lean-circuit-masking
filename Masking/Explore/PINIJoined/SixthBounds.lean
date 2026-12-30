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

private theorem ratio_spec {S : Set ℕ} {l u : ℕ} (h : CostRange S l u) (hl : 0 < l) :
    ∃ a, IsLeast S a ∧ 1 ≤ (u : ℚ) / a ∧ (u : ℚ) / a ≤ (u : ℚ) / l :=
  CostRange.ratio h hl

/-- Ratios of the four two-share gate intervals at positive widths. -/
theorem seed_ratio_bounds (k : ℕ) (hk : 3 ≤ k) :
    (∃ a, IsLeast (twoGates (IsPINIA2B (k := k))) a ∧
      1 ≤ (seedUpper false k : ℚ) / a ∧
      (seedUpper false k : ℚ) / a ≤ (seedUpper false k : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsPINIB2A (k := k))) a ∧
      1 ≤ (7 : ℚ) / a ∧ (7 : ℚ) / a ≤ (7 : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsSNIA2B (k := k))) a ∧
      1 ≤ (seedUpper true k : ℚ) / a ∧
      (seedUpper true k : ℚ) / a ≤ (seedUpper true k : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsSNIB2A (k := k))) a ∧
      1 ≤ (7 : ℚ) / a ∧ (7 : ℚ) / a ≤ (7 : ℚ) / 5) := by
  have h := (seed_two_share_costs k).1
  rw [ite_eq_right (by omega)] at h
  exact ⟨ratio_spec (l := 5) h.1 (by norm_num), ratio_spec (l := 5) h.2.1 (by norm_num),
    ratio_spec (l := 5) h.2.2.1 (by norm_num), ratio_spec (l := 5) h.2.2.2 (by norm_num)⟩

/-- Ratios for the registered gate-independent register and depth intervals. -/
theorem register_ratio_bounds (n k t : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    let a := regCosts n k t (addEncoding n (BitVec k)) (xorEncoding n k)
    let b := regCosts n k t (xorEncoding n k) (addEncoding n (BitVec k))
    (∃ x, IsLeast (a (·.regCount)) x ∧
      1 ≤ (bestRegsA n k : ℚ) / x ∧
      (bestRegsA n k : ℚ) / x ≤ (bestRegsA n k : ℚ) / n) ∧
    (∃ x, IsLeast (b (·.regCount)) x ∧
      1 ≤ (bestRegsB n k : ℚ) / x ∧
      (bestRegsB n k : ℚ) / x ≤ (bestRegsB n k : ℚ) / n) ∧
    (∃ x, IsLeast (a (·.depth regCost)) x ∧
      1 ≤ (bestDepthA n k : ℚ) / x ∧
      (bestDepthA n k : ℚ) / x ≤ (bestDepthA n k : ℚ) / 1) ∧
    (∃ x, IsLeast (b (·.depth regCost)) x ∧
      1 ≤ (bestDepthB n k : ℚ) / x ∧
      (bestDepthB n k : ℚ) / x ≤ (bestDepthB n k : ℚ) / 1) := by
  have h := register_ranges hn hk ht
  dsimp at h
  exact ⟨ratio_spec (l := n) h.1 (by omega), ratio_spec (l := n) h.2.1 (by omega),
    ratio_spec (l := 1) h.2.2.1 (by norm_num), ratio_spec (l := 1) h.2.2.2 (by norm_num)⟩

end Masking.PINIJoined
