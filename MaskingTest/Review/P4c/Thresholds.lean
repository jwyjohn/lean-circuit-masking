/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.FixedLength

/-! # Scope of the length, width and ARX comparisons -/

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined Filter

namespace MaskingTest.Review.P4c

/-- At zero or one share both minima agree with the direct costs for every length. -/
theorem leaf_costs {n : ℕ} (hn : n ≤ 1) (k m : ℕ) :
    (pathGates n k m, pathWords n k m) = (m*n, 0) := by
  have h : ¬ 2 ≤ n := by omega
  have s := Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n
  have t := Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n
  rw [pathGates, pathWords, inputGates, inputWords, (xorRecA2B_savings n k).2,
    recA2B_randCount, xorRecB2A, s.2.1, Rec.Adder.b2aGates, xorRecA2B, t.2.1,
    recB2ARand, recA2BRand]
  simp [h, Rec.treeSum_leaf _ (show n < 2 by omega)]

/-- The first widths for the fifteen paths characterize strict savings on the full domain. -/
theorem width_criterion (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (pathGates n k m < D.net.gates ↔ 2 ≤ n ∧ 2 ≤ m ∧ gateWidth n m ≤ k) ∧
    (pathWords n k m < D.net.rands ↔ 2 ≤ n ∧ 2 ≤ m ∧ wordWidth n m ≤ k) := by
  by_cases hn : 2 ≤ n
  · by_cases hm : 2 ≤ m
    · simpa only [hn, hm, true_and] using fixed_length_widths hn hm k
    dsimp only
    rw [(directSum_cost _ _).1, (directSum_cost _ _).2]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp
    · have := compact_lt_minima hn k
      simp only [one_mul]
      omega
  have h : n ≤ 1 := by omega
  have := Prod.mk.inj (leaf_costs h k m)
  dsimp only
  rw [(directSum_cost _ _).1, (directSum_cost _ _).2,
    (compactAdd_cost_small n k (.inr h)).1, (compactAdd_cost_small n k (.inr h)).2, mul_zero]
  omega

/-- Beyond any proposed share and width cutoffs, one conversion pair saves both
resources at every length of at least three operands. -/
theorem no_uniform_share_threshold (N K : ℕ) :
    ∃ n ≥ N, ∃ k ≥ K, ∀ m, 2 ≤ m →
      let D := directSum (compactAdd n k) m
      let S := convSum (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (xorRecA2B n k)) m
      S.net.gates < D.net.gates ∧ S.net.rands < D.net.rands := by
  let n := max N 2
  obtain ⟨j,h⟩ := eventually_atTop.mp (paths_eventually_lt (n := n) (le_max_right _ _))
  refine ⟨n, le_max_left _ _, max K j, le_max_left _ _, fun m hm => ?_⟩
  obtain ⟨g,w⟩ := h (max K j) (le_max_right _ _) m hm
  exact ⟨(path_savings _ _ _).1.mp g, (path_savings _ _ _).2.mp w⟩

/-- A strict ARX saving requires a positive round count and exactly the
corresponding strict saving for a single addition. -/
theorem rounds_iff {n k r : ℕ} (c : AddCircuit n k) (B A : Conv n k)
    (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let D := directRounds c a b key m
    let S := arxRounds B A a b key m
    (S.net.gates < D.net.gates ↔ 0 < m ∧ (convAdder B A).gates < c.size) ∧
    (S.net.rands < D.net.rands ↔ 0 < m ∧ (convAdder B A).rands < c.randCount) := by
  dsimp only
  rw [arxRounds_gates, arxRounds_rands, (directRounds_cost _ _ _ _ _).1,
    (directRounds_cost _ _ _ _ _).2, convAdder_gates, convAdder_rands]
  by_cases hm : 0 < m
  · rw [Nat.mul_lt_mul_left hm, Nat.mul_lt_mul_left hm]
    omega
  simp [show m = 0 by omega]

example (m : ℕ) :
    let B := Conv.ofCircuit (a2bWires 1)
    let S := convSum B B m
    let D := directSum (compactAdd 2 1) m
    S.net.gates = D.net.gates ∧ S.net.rands = D.net.rands := by
  dsimp only
  rw [(convSum_cost _ _ _).1, (convSum_cost _ _ _).2, (directSum_cost _ _).1,
    (directSum_cost _ _).2, (compactAdd_cost_small 2 1 (.inl le_rfl)).1,
    (compactAdd_cost_small 2 1 (.inl le_rfl)).2]
  change (m+1)*0 + m*2 + 0 = m*2 ∧ (m+1)*0 + 0 = m*0
  simp

example (m : ℕ) :
    let S := convSum (Conv.ofCircuit (evenB2A 2)) (Conv.ofCircuit (logA2B 2)) m
    let D := directSum (compactAdd 2 2) m
    (S.net.gates < D.net.gates ↔ 13 ≤ m) ∧ (S.net.rands < D.net.rands ↔ 3 ≤ m) := by
  dsimp only
  rw [(convSum_cost _ _ _).1, (convSum_cost _ _ _).2, (directSum_cost _ _).1,
    (directSum_cost _ _).2, (compactAdd_two_cost 2 le_rfl).1, (compactAdd_two_cost 2 le_rfl).2]
  simp only [evenB2A_size, evenB2A_randCount, logA2B_size, logA2B_randCount,
    show ksRounds 2 = 1 by decide]
  omega

end MaskingTest.Review.P4c
