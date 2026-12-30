/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.GateBounds
public import Masking.Explore.PINILimits.Four
public import Masking.Explore.PINIConv.RefreshConversions

/-!
# Two-share gate minima

The circuit lower bounds apply to the classes used by the gate minima.
The balanced conversion with XOR refreshes also supplies an upper bound.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

variable {k : ℕ}

/-- Both two-share order-one PINI gate minima lie in finite intervals for `k ≥ 2`. -/
theorem gate_intervals_joined (hk : 2 ≤ k) :
    4 ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(min (5 * k + 5) (28 * ksRounds k - 1) : ℕ) ∧
    4 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 :=
  gate_intervals_four hk (PINILimits.four_le_size_of_isPINI_a2b hk)
    (PINILimits.four_le_size_of_isPINI_b2a hk)

/-- Four gates and one random word attain both two-share order-one PINI minima at width two. -/
theorem gate_minima_two_joined :
    piniA2BGateComplexity 2 = 4 ∧ piniB2AGateComplexity 2 = 4 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIA2B c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIB2A c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 :=
  gate_minima_two (PINILimits.four_le_size_of_isPINI_a2b le_rfl)
    (PINILimits.four_le_size_of_isPINI_b2a le_rfl)
    PINILimits.exists_isPINI_a2b_two PINILimits.exists_isPINI_b2a_two

/-- Two-share order-one PINI A2B requires at least four gates for `k ≥ 2`. -/
theorem four_le_piniA2BGateComplexity (hk : 2 ≤ k) : 4 ≤ piniA2BGateComplexity k :=
  (gate_intervals_joined hk).1

/-- Two-share order-one PINI B2A requires at least four gates for `k ≥ 2`. -/
theorem four_le_piniB2AGateComplexity (hk : 2 ≤ k) : 4 ≤ piniB2AGateComplexity k :=
  (gate_intervals_joined hk).2.2.1

/-- The two-share order-one PINI A2B minimum at width two is four gates. -/
theorem piniA2BGateComplexity_two : piniA2BGateComplexity 2 = 4 :=
  gate_minima_two_joined.1

/-- The two-share order-one PINI B2A minimum at width two is four gates. -/
theorem piniB2AGateComplexity_two : piniB2AGateComplexity 2 = 4 :=
  gate_minima_two_joined.2.1

/-- At two shares the balanced tree has just one merge. -/
theorem xorRecA2B_two_cost (k : ℕ) :
    (xorRecA2B 2 k).size = 24 * ksRounds k + 7 ∧
    (xorRecA2B 2 k).randCount = 3 * ksRounds k + 1 := by
  obtain ⟨hg, hw⟩ := xorRecA2B_savings 2 k
  have g := recA2B_size_pow 1 k
  have w := recA2B_randCount_pow 1 k
  rw [Rec.treeSum_split _ le_rfl, Rec.treeSum_leaf _ (by decide), RefreshKS.saving] at hg
  norm_num at hg g w
  rw [show (recA2B (2 ^ 1) k).size = (recA2B 2 k).size from rfl] at g
  rw [g] at hg
  have := one_le_ksRounds k
  exact ⟨by omega, hw.trans w⟩

/-- The balanced A2B gives a third upper bound. The two-bit witnesses
also sharpen both upper endpoints at width two. -/
theorem gate_intervals_sharp (hk : 2 ≤ k) :
    4 ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(if k = 2 then 4 else
      min (5 * k + 5) (min (28 * ksRounds k - 1) (24 * ksRounds k + 7)) : ℕ) ∧
    4 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ ↑(if k = 2 then 4 else 7 : ℕ) := by
  obtain ⟨la, ua, lb, ub⟩ := gate_intervals_joined hk
  refine ⟨la, ?_, lb, ?_⟩
  · by_cases h : k = 2
    · subst k
      simp [piniA2BGateComplexity_two]
    have hv : IsPINIA2B (xorRecA2B 2 k) :=
      ⟨(xorRec_interfaces 2 k).1, xorRecA2B_implements 2 k, xorRecA2B_isPINI 2 k 1⟩
    have hx := minCost_le (cost := fun c : A2BCircuit k => c.size) hv
    rw [(xorRecA2B_two_cost k).1] at hx
    rw [ite_eq_right h, ← min_assoc]
    rcases le_total (min (5 * k + 5) (28 * ksRounds k - 1)) (24 * ksRounds k + 7) with hl | hl
    · rwa [min_eq_left hl]
    · rw [min_eq_right hl]
      exact hx
  · split
    next h => subst k; simp [piniB2AGateComplexity_two]
    exact ub

/-- At widths at least three, independent lower bounds also combine
with the improved upper bound from the balanced conversion. -/
theorem gate_intervals_of_bounds {a b : ℕ} (hk : 3 ≤ k)
    (ha : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → a ≤ c.size)
    (hb : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → b ≤ c.size) :
    (a : ℕ∞) ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(min (5*k+5) (min (28*ksRounds k-1) (24*ksRounds k+7)) : ℕ) ∧
    (b : ℕ∞) ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 := by
  have h := (gate_intervals_sharp (k := k) (by omega)).2.1
  rw [ite_eq_right (by omega)] at h
  exact ⟨le_piniA2BGateComplexity_iff.mpr ha, h, le_piniB2AGateComplexity_iff.mpr hb,
    piniB2AGateComplexity_le k⟩

end Masking.PINIJoined
