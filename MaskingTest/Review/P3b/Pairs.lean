/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumCosts

/-!
# Separate and simultaneous savings in the nine two-share pairs
-/

namespace MaskingTest.Review.P3b

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

private theorem logRange (k : ℕ) :
    (16 + (28 * ksRounds k - 1) < 12 * k - 8 ↔ k = 9 ∨ 12 ≤ k) ∧
    (46 + (28 * ksRounds k - 1) < 12 * k - 8 ↔ 14 ≤ k) := by
  by_cases h : 27 ≤ k
  · have h' := (logA2B_lt_goubinOne_iff k).2 h
    rw [logA2B_size, goubinA2BOneRand_size_all] at h'
    omega
  have finite : ∀ i : Fin 27,
      (16 + (28 * ksRounds i.val - 1) < 12 * i.val - 8 ↔ i.val = 9 ∨ 12 ≤ i.val) ∧
      (46 + (28 * ksRounds i.val - 1) < 12 * i.val - 8 ↔ 14 ≤ i.val) := by decide +kernel
  exact finite ⟨k,by omega⟩

/-- For each input circuit, compare every output circuit with direct carry addition.
The two columns describe strict savings in gates and in declared words. -/
theorem pair_savings {k : ℕ} {B : ConvCircuit 2 k} (hb : TwoB B) :
    let wins (A : ConvCircuit 2 k) (g : Prop) (w : ℕ) :=
      let D := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
      (D.gates < (carryAdd 2 k).size ↔ g) ∧ (D.rands < (carryAdd 2 k).randCount ↔ w ≤ k)
    wins (goubinA2BOneRand k) ((if B.size = 7 then 5 else 9) ≤ k) 4 ∧
    wins (evenA2B k) ((if B.size = 7 then 6 else 11) ≤ k) 4 ∧
    wins (logA2B k) (if B.size = 7 then k = 9 ∨ 12 ≤ k else 14 ≤ k) 7 := by
  have sizes : B.size = 7 ∨ B.size = 22 := by
    rcases hb with rfl | rfl | rfl
    · exact .inl (oneWordB2A_size k)
    · exact .inl (goubinB2AOneRand_size k)
    · exact .inr (evenB2A_size k)
  simp only [convAdder_gates, convAdder_rands,
    hb.cost.2, goubinA2BOneRand_size_all, goubinA2BOneRand_randCount, evenA2B_size_all,
    evenA2B_randCount, logA2B_size, logA2B_randCount]
  by_cases hk : 2 ≤ k
  · obtain ⟨hg,hw⟩ := carryAdd_two_cost k hk
    obtain ⟨h₁,h₂⟩ := logRange k
    split_ifs <;> omega
  · obtain ⟨hg,hw⟩ := carryAdd_cost_small 2 k (.inl (by omega))
    split_ifs <;> omega

/-- One pair attains both separate minima exactly through width 26. -/
theorem common_minimum (k : ℕ) :
    (∃ B A : ConvCircuit 2 k, TwoB B ∧ TwoA A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).gates = (twoGateAdder k).gates ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands = (goubinAdder k).rands) ↔
    k ≤ 26 := by
  constructor
  · rintro ⟨B,A,hb,ha,hg,hw⟩
    rw [(twoGateAdder_cost k).1, convAdder_gates, Conv.ofCircuit_gates, Conv.ofCircuit_gates] at hg
    rw [goubinAdder_rands, convAdder_rands, Conv.ofCircuit_rands, Conv.ofCircuit_rands,
      hb.cost.2] at hw
    have := hb.cost.1
    by_contra hk
    have h := (logA2B_lt_goubinOne_iff k).2 (by omega)
    rw [logA2B_size, goubinA2BOneRand_size_all] at h
    rcases ha with rfl | rfl | rfl
    · rw [goubinA2BOneRand_size_all] at hg
      omega
    · rw [evenA2B_size_all] at hg
      omega
    · rw [logA2B_randCount] at hw
      omega
  · intro hk
    refine ⟨oneWordB2A k, twoGateA k, .inl rfl, twoGateA_mem k, rfl, ?_⟩
    change (twoGateAdder k).rands = _
    rw [(twoGateAdder_cost k).2, goubinAdder_rands, ite_eq_right (by omega)]

end MaskingTest.Review.P3b
