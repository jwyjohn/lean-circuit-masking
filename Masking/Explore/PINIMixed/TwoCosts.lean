/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Joined

/-!
# Two-share addition costs

Minimize gates and random words separately over three B2A circuits and
three A2B circuits. The two operands use independent copies of the same
B2A. All nine pairs implement the same addition.
-/

@[expose] public section

namespace Masking.PINIMixed

open PINIConv PINIJoined

variable {k : ℕ} {B A : ConvCircuit 2 k}

/-- The three two-share input conversions in the comparison. -/
def TwoB (B : ConvCircuit 2 k) : Prop :=
  B = oneWordB2A k ∨ B = goubinB2AOneRand k ∨ B = evenB2A k

/-- The three two-share output conversions in the comparison. -/
def TwoA (A : ConvCircuit 2 k) : Prop :=
  A = goubinA2BOneRand k ∨ A = evenA2B k ∨ A = logA2B k

/-- Use the prefix A2B exactly when it saves gates. -/
def twoGateA (k : ℕ) : ConvCircuit 2 k :=
  if 27 ≤ k then logA2B k else goubinA2BOneRand k

/-- The chosen A2B belongs to the comparison set. -/
theorem twoGateA_mem (k : ℕ) : TwoA (twoGateA k) := by
  unfold TwoA twoGateA
  split <;> simp

/-- Each input candidate gives a complete PINI conversion. -/
theorem TwoB.valid (h : TwoB B) : Conv.Valid B Conv.IsB2A B.size B.randCount := by
  rcases h with rfl | rfl | rfl
  · exact ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (oneWordB2A_buildOk k),
      MaskedCircuit.complete_build _ _ _ _ _ _, oneWordB2A_implements k,
      oneWordB2A_isPINI k, rfl, rfl⟩
  · exact ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k),
      MaskedCircuit.complete_build _ _ _ _ _ _, goubinB2AOneRand_implements k,
      goubinB2AOneRand_isPINI k, rfl, rfl⟩
  · rw [evenB2A_size, evenB2A_randCount]
    exact evenB2A_cell k

/-- Each output candidate gives a complete PINI conversion. -/
theorem TwoA.valid (h : TwoA A) : Conv.Valid A Conv.IsA2B A.size A.randCount := by
  rcases h with rfl | rfl | rfl
  · exact ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k),
      MaskedCircuit.complete_build _ _ _ _ _ _, goubinA2BOneRand_implements k,
      goubinA2BOneRand_isPINI k, rfl, rfl⟩
  · rw [evenA2B_size_all, evenA2B_randCount]
    exact evenA2B_cell k
  · rw [logA2B_size, logA2B_randCount]
    exact logA2B_cell k

/-- Each input candidate uses at least seven gates and exactly one word. -/
theorem TwoB.cost (h : TwoB B) : 7 ≤ B.size ∧ B.randCount = 1 := by
  rcases h with rfl | rfl | rfl <;>
    simp only [oneWordB2A_size, oneWordB2A_randCount, goubinB2AOneRand_size,
      goubinB2AOneRand_randCount, evenB2A_size, evenB2A_randCount] <;> decide

/-- The initial ten gates remain at width zero. -/
theorem goubinA2BOneRand_size_all (k : ℕ) :
    (goubinA2BOneRand k).size = 10 + 5 * (k - 1) := by
  cases k with
  | zero => decide +kernel
  | succ k => rw [goubinA2BOneRand_size _ (by omega)]; omega

/-- The prefix circuit saves gates against the one-word loop from width 27. -/
theorem logA2B_lt_goubinOne_iff (k : ℕ) :
    (logA2B k).size < (goubinA2BOneRand k).size ↔ 27 ≤ k := by
  have h := Joined.ksA2B_size_lt_shortBound_iff k
  rw [ksA2B_size] at h
  rw [logA2B_size, goubinA2BOneRand_size_all]
  have := one_le_ksRounds k
  omega

/-- Exact gate and word counts of the output conversion chosen by gate count. -/
theorem twoGateA_cost (k : ℕ) :
    (twoGateA k).size = min (10 + 5 * (k - 1)) (28 * ksRounds k - 1) ∧
    (twoGateA k).randCount = if 27 ≤ k then 4 else 1 := by
  have h := logA2B_lt_goubinOne_iff k
  rw [logA2B_size, goubinA2BOneRand_size_all] at h
  unfold twoGateA
  split
  · rw [logA2B_size, logA2B_randCount]
    omega
  · rw [goubinA2BOneRand_size_all, goubinA2BOneRand_randCount]
    omega

/-- A lower bound on each cost for every output candidate. -/
theorem TwoA.cost (h : TwoA A) : (twoGateA k).size ≤ A.size ∧ 1 ≤ A.randCount := by
  rw [(twoGateA_cost k).1]
  rcases h with rfl | rfl | rfl
  · rw [goubinA2BOneRand_size_all, goubinA2BOneRand_randCount]
    omega
  · rw [evenA2B_size_all, evenA2B_randCount]
    omega
  · rw [logA2B_size, logA2B_randCount]
    omega

/-- The adder that minimizes gates in the comparison. -/
abbrev twoGateAdder (k : ℕ) :=
  convAdder (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (twoGateA k))

/-- Exact counts of the gate minimizer. -/
theorem twoGateAdder_cost (k : ℕ) :
    (twoGateAdder k).gates = 16 + min (10 + 5 * (k - 1)) (28 * ksRounds k - 1) ∧
    (twoGateAdder k).rands = if 27 ≤ k then 6 else 3 := by
  rw [convAdder_gates, convAdder_rands, Conv.ofCircuit_gates, Conv.ofCircuit_gates,
    Conv.ofCircuit_rands, Conv.ofCircuit_rands, oneWordB2A_size, oneWordB2A_randCount,
    (twoGateA_cost k).1, (twoGateA_cost k).2]
  split <;> exact ⟨rfl,rfl⟩

/-- The gate minimizer has single-circuit realizations for addition and rounds. -/
theorem twoGateAdder_use (k : ℕ) :
    ConversionUse (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (twoGateA k))
      (twoGateAdder k).gates (twoGateAdder k).rands := by
  rw [convAdder_gates, convAdder_rands]
  exact conversionUse (TwoB.valid (B := oneWordB2A k) (.inl rfl)) (twoGateA_mem k).valid

/-- Possible values of one network cost over all nine circuit pairs. -/
def twoCosts (k : ℕ) (cost : MNet 2 k (Fin 2) AdderIdx → ℕ) : Set ℕ :=
  {z | ∃ B A : ConvCircuit 2 k, TwoB B ∧ TwoA A ∧
    cost (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)) = z}

/-- The gate minimum is attained by `twoGateAdder`. The word minimum
is attained by `goubinAdder` at every width. -/
theorem twoAdder_minima (k : ℕ) :
    IsLeast (twoCosts k MNet.gates) (twoGateAdder k).gates ∧
    IsLeast (twoCosts k MNet.rands) (goubinAdder k).rands := by
  constructor
  · refine ⟨⟨_, _, .inl rfl, twoGateA_mem k, rfl⟩, ?_⟩
    rintro z ⟨B,A,hb,ha,rfl⟩
    rw [convAdder_gates, convAdder_gates, Conv.ofCircuit_gates, Conv.ofCircuit_gates,
      Conv.ofCircuit_gates, Conv.ofCircuit_gates, oneWordB2A_size]
    have := hb.cost
    have := ha.cost
    omega
  · refine ⟨⟨_, _, .inr (.inl rfl), .inl rfl, rfl⟩, ?_⟩
    rintro z ⟨B,A,hb,ha,rfl⟩
    rw [goubinAdder_rands, convAdder_rands, Conv.ofCircuit_rands, Conv.ofCircuit_rands,
      hb.cost.2]
    have := ha.cost
    omega

/-- Two shares give a linear cost for direct addition from width two. -/
theorem carryAdd_two_cost (k : ℕ) (hk : 2 ≤ k) :
    (carryAdd 2 k).size = 12 * k - 8 ∧ (carryAdd 2 k).randCount = k := by
  obtain ⟨hg, hw⟩ := carryAdd_cost 2 k (by decide) hk
  rw [hg, hw, show 2 * (2 - 1) / 2 = 1 by decide, Nat.mul_one]
  norm_num
  omega

/-- Exact strict savings of the two separate minima. -/
theorem twoAdder_vs_carryAdd (k : ℕ) :
    ((twoGateAdder k).gates < (carryAdd 2 k).size ↔ 5 ≤ k) ∧
    ((goubinAdder k).rands < (carryAdd 2 k).randCount ↔ 4 ≤ k) := by
  rw [(twoGateAdder_cost k).1, goubinAdder_rands]
  by_cases hk : 2 ≤ k
  · obtain ⟨hg, hw⟩ := carryAdd_two_cost k hk
    have h := logA2B_lt_goubinOne_iff k
    rw [logA2B_size, goubinA2BOneRand_size_all] at h
    omega
  · obtain ⟨hg, hw⟩ := carryAdd_cost_small 2 k (.inl (by omega))
    omega

/-- Exactly the widths at which a candidate pair can save gates or words. -/
theorem twoCosts_lt_carryAdd_iff (k : ℕ) :
    ((∃ g ∈ twoCosts k MNet.gates, g < (carryAdd 2 k).size) ↔ 5 ≤ k) ∧
    ((∃ w ∈ twoCosts k MNet.rands, w < (carryAdd 2 k).randCount) ↔ 4 ≤ k) := by
  obtain ⟨hg, hw⟩ := twoAdder_minima k
  rw [← (twoAdder_vs_carryAdd k).1, ← (twoAdder_vs_carryAdd k).2]
  exact ⟨⟨fun ⟨_,h,l⟩ => lt_of_le_of_lt (hg.2 h) l, fun h => ⟨_,hg.1,h⟩⟩,
    ⟨fun ⟨_,h,l⟩ => lt_of_le_of_lt (hw.2 h) l, fun h => ⟨_,hw.1,h⟩⟩⟩

end Masking.PINIMixed
