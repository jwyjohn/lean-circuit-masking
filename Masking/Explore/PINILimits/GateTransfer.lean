/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Thirteen
public import Masking.Explore.PINILimits.TwentyThree
public import Masking.Explore.PINILimits.Minima

/-!
# Transfer gate intervals between probing security and PINI

The arithmetic refresh costs two gates. A lower bound for PINI thus
gives a probing lower bound after subtracting two. A probing upper bound
gives a PINI upper bound after adding two.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv

variable {k l u : ℕ}

/-- Integer intervals for PINI imply intervals for probing security. -/
theorem probing_gate_interval_of_pini (hl : ↑l ≤ piniA2BGateComplexity k)
    (hu : piniA2BGateComplexity k ≤ ↑u) :
    ↑(l - 2) ≤ a2bGateComplexity k ∧ a2bGateComplexity k ≤ ↑u := by
  refine ⟨?_, (a2bGateComplexity_le_pini k).trans hu⟩
  obtain ⟨c,_,he⟩ := exists_cost_eq_minCost (cost := fun c : A2BCircuit k => c.size)
    (show ∃ c : A2BCircuit k, IsSecureA2B c from ⟨_, isSecureA2B_goubinA2B k⟩)
  have hh : (l : ℕ∞) ≤ (c.size : ℕ∞) + 2 := by
    rw [he]
    exact hl.trans (piniA2BGateComplexity_le_add_two k)
  have hn : l ≤ c.size + 2 := by exact_mod_cast hh
  change ↑(l - 2) ≤ minCost IsSecureA2B (fun c : A2BCircuit k => c.size)
  rw [← he]
  exact Nat.cast_le.mpr (by omega)

/-- Integer intervals for probing security imply intervals for PINI. -/
theorem pini_gate_interval_of_probing (hl : ↑l ≤ a2bGateComplexity k)
    (hu : a2bGateComplexity k ≤ ↑u) :
    ↑l ≤ piniA2BGateComplexity k ∧ piniA2BGateComplexity k ≤ ↑(u + 2) := by
  refine ⟨hl.trans (a2bGateComplexity_le_pini k), (piniA2BGateComplexity_le_add_two k).trans ?_⟩
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact add_le_add_left hu _

/-- Gate intervals at widths three and four in the two security models. -/
theorem small_a2b_gate_intervals :
    (5 ≤ piniA2BGateComplexity 3 ∧ piniA2BGateComplexity 3 ≤ 13) ∧
    (5 ≤ piniA2BGateComplexity 4 ∧ piniA2BGateComplexity 4 ≤ 23) ∧
    (3 ≤ a2bGateComplexity 3 ∧ a2bGateComplexity 3 ≤ 13) ∧
    (3 ≤ a2bGateComplexity 4 ∧ a2bGateComplexity 4 ≤ 23) := by
  have h₃ := five_le_piniA2BGateComplexity (k := 3) le_rfl
  have h₄ := five_le_piniA2BGateComplexity (k := 4) (by decide)
  exact ⟨⟨h₃,piniA2BGateComplexity_three_le_thirteen⟩,⟨h₄,piniA2BGateComplexity_four_le⟩,
    probing_gate_interval_of_pini (l := 5) (u := 13) h₃ piniA2BGateComplexity_three_le_thirteen,
    probing_gate_interval_of_pini (l := 5) (u := 23) h₄ piniA2BGateComplexity_four_le⟩

end Masking.PINILimits
