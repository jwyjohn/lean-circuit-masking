/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.PrefixCells
public import Masking.Explore.PINIMixed.SumCosts

/-!
# Exact widths for two-share addition through conversions

The compact cost is constant on each prefix interval. The two linear
output conversions can save gates near the start of an interval.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv

/-- Widths where the seven-gate B2A and one-word Goubin A2B save gates. -/
def GateWidths (k : ℕ) : Prop := 4 ≤ k ∧ k ≤ 15 ∨ 18 ≤ k ∧ k ≤ 20

/-- Decide the two intervals by their endpoints. -/
instance (k : ℕ) : Decidable (GateWidths k) := by unfold GateWidths; infer_instance

/-- Widths where the seven-gate B2A and even-mask A2B save gates. -/
def EvenWidths (k : ℕ) : Prop := k = 4 ∨ 6 ≤ k ∧ k ≤ 8 ∨ 10 ≤ k ∧ k ≤ 12

/-- Each additional prefix round costs 24 gates and three random words. -/
theorem compactAdd_two_cost (k : ℕ) (hk : 2 ≤ k) :
    (compactAdd 2 k).size = 24 * ksRounds k + 4 ∧
    (compactAdd 2 k).randCount = 3 * ksRounds k := by
  obtain ⟨hg,hw⟩ := compactAdd_cost 2 k le_rfl hk
  norm_num at hg hw
  have := one_le_ksRounds k
  omega

private theorem intervals (k : ℕ) (hk : 2 ≤ k) :
    (5*k + 21 < 24 * ksRounds k + 4 ↔ GateWidths k) ∧
    (6*k + 24 < 24 * ksRounds k + 4 ↔ EvenWidths k) ∧
    24 * ksRounds k + 4 < 5*k + 51 ∧
    5*k + 21 ≠ 24 * ksRounds k + 4 ∧
    (1 < ksRounds k ↔ 4 ≤ k) ∧ (2 < ksRounds k ↔ 6 ≤ k) := by
  unfold GateWidths EvenWidths
  have h := logA2B_lt_goubinOne_iff k
  rw [logA2B_size, goubinA2BOneRand_size k (by omega)] at h
  have r := one_le_ksRounds k
  by_cases hs : k ≤ 12
  · rw [ksRounds_small k hs]
    split_ifs <;> omega
  have hl : 4 ≤ ksRounds k := by
    have hp := Nat.clog_le_iff_le_pow (b := 2) (x := k - 1) (y := 3) (by decide)
    unfold ksRounds
    norm_num at hp
    omega
  by_cases hb : 27 ≤ k
  · omega
  have h₄ := (prefix_interval k 4).mpr
  have h₅ := (prefix_interval k 5).mpr
  norm_num at h₄ h₅
  omega

private theorem compare (k : ℕ) (B : ConvCircuit 2 k) (hb : TwoB B) :
    let wins (A : ConvCircuit 2 k) (g : Prop) (w : ℕ) :=
      let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
      (N.gates < (compactAdd 2 k).size ↔ g) ∧ (N.rands < (compactAdd 2 k).randCount ↔ w ≤ k)
    wins (goubinA2BOneRand k) (B.size = 7 ∧ GateWidths k) 4 ∧
    wins (evenA2B k) (B.size = 7 ∧ EvenWidths k) 4 ∧
    wins (logA2B k) False 6 := by
  have sizes : B.size = 7 ∨ B.size = 22 := by
    rcases hb with rfl | rfl | rfl
    · exact Or.inl (oneWordB2A_size k)
    · exact Or.inl (goubinB2AOneRand_size k)
    · exact Or.inr (evenB2A_size k)
  simp only [convAdder_gates, convAdder_rands, iff_false,
    hb.cost.2, goubinA2BOneRand_size_all, goubinA2BOneRand_randCount, evenA2B_size_all,
    evenA2B_randCount, logA2B_size, logA2B_randCount]
  have := one_le_ksRounds k
  by_cases hk : 2 ≤ k
  · obtain ⟨hg, hw⟩ := compactAdd_two_cost k hk
    obtain ⟨ha, he, hl, _, h₁, h₂⟩ := intervals k hk
    rw [← ha, ← he]
    rcases sizes with h | h <;> omega
  · obtain ⟨hg,hw⟩ := compactAdd_cost_small 2 k (.inl (by omega))
    unfold GateWidths EvenWidths
    omega

/-- Strict savings for all nine networks. The two seven-gate input
conversions have identical thresholds. The even-mask input never saves gates. -/
theorem nine_vs_compact (k : ℕ) :
    let wins (B A : ConvCircuit 2 k) (g : Prop) (w : ℕ) :=
      let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
      (N.gates < (compactAdd 2 k).size ↔ g) ∧ (N.rands < (compactAdd 2 k).randCount ↔ w ≤ k)
    let row (B : ConvCircuit 2 k) (g e : Prop) :=
      wins B (goubinA2BOneRand k) g 4 ∧ wins B (evenA2B k) e 4 ∧ wins B (logA2B k) False 6
    row (oneWordB2A k) (GateWidths k) (EvenWidths k) ∧
    row (goubinB2AOneRand k) (GateWidths k) (EvenWidths k) ∧
    row (evenB2A k) False False := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [oneWordB2A_size, true_and] using compare k (oneWordB2A k) (.inl rfl)
  · simpa only [goubinB2AOneRand_size, true_and] using
      compare k (goubinB2AOneRand k) (.inr (.inl rfl))
  · simpa only [evenB2A_size, show (22 : ℕ) ≠ 7 by decide, false_and] using
      compare k (evenB2A k) (.inr (.inr rfl))

/-- The separate minima have the same strict thresholds as the Goubin pair.
The compact and minimum conversion gate counts never tie. -/
theorem twoAdder_vs_compact (k : ℕ) :
    ((twoGateAdder k).gates < (compactAdd 2 k).size ↔ GateWidths k) ∧
    ((compactAdd 2 k).size < (twoGateAdder k).gates ↔ ¬ GateWidths k) ∧
    ((goubinAdder k).gates < (compactAdd 2 k).size ↔ GateWidths k) ∧
    ((goubinAdder k).rands < (compactAdd 2 k).randCount ↔ 4 ≤ k) ∧
    ((twoGateAdder k).rands < (compactAdd 2 k).randCount ↔ 4 ≤ k) := by
  rw [(twoGateAdder_cost k).1, (twoGateAdder_cost k).2]
  have h := (nine_vs_compact k).2.1.1
  have := one_le_ksRounds k
  refine ⟨?_, ?_, h.1, h.2, ?_⟩
  all_goals
    by_cases hk : 2 ≤ k
    · obtain ⟨hg, hw⟩ := compactAdd_two_cost k hk
      obtain ⟨ha, _, _, hn, h₁, h₂⟩ := intervals k hk
      first | rw [← ha]; omega | split_ifs <;> omega
    · obtain ⟨hg,hw⟩ := compactAdd_cost_small 2 k (.inl (by omega))
      first | unfold GateWidths; omega | split_ifs <;> omega

end Masking.PINIJoined
