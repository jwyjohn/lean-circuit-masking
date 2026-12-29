/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TwoWidths

/-!
# Pareto comparisons for direct and conversion adders

A tied pair of costs keeps both implementations. An improvement must
be strict in at least one of gates and declared random words.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed

/-- The first pair is weakly cheaper in both coordinates and strictly cheaper in one. -/
def Dominates (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ (a.1 < b.1 ∨ a.2 < b.2)

/-- Membership in the Pareto frontier of a list of cost pairs. -/
def OnFrontier (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  p ∈ ps ∧ ∀ q ∈ ps, ¬ Dominates q p

/-- Gates and declared random words of a Boolean adder. -/
def directCost {n k : ℕ} (c : AddCircuit n k) := (c.size, c.randCount)

/-- Costs of the three direct circuits in the comparison. -/
def directCosts (n k : ℕ) :=
  [directCost (carryAdd n k), directCost (ksPiniAdd n k), directCost (compactAdd n k)]

/-- Exact reverse comparison including the equal word counts at 3, 9 and 12 bits. -/
theorem carryAdd_randCount_lt_compact_iff (n k : ℕ) :
    (carryAdd n k).randCount < (compactAdd n k).randCount ↔
      2 ≤ n ∧ (k = 2 ∨ 4 ≤ k ∧ k ≤ 8 ∨ k = 10 ∨ k = 11) := by
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · rw [(carryAdd_cost_small n k hs).2, (compactAdd_cost_small n k hs).2]
    omega
  by_cases hk : k ≤ 12
  · have hn : 2 ≤ n := by omega
    have : 2 * 1 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
    have hq : 0 < n * (n-1) / 2 := by omega
    rw [(carryAdd_cost n k hn (by omega)).2, (compactAdd_cost n k hn (by omega)).2,
      Nat.mul_lt_mul_right hq, ksRounds_small k hk]
    split_ifs <;> omega
  have := (compactAdd_randCount_lt_carryAdd_iff n k).mpr (by omega)
  omega

/-- Among direct adders, the two prefix adders coincide on the small branch.
At width three the compact and carry costs coincide for every share count. -/
theorem direct_frontier (n k : ℕ) :
    let S := directCosts n k
    (OnFrontier (directCost (carryAdd n k)) S ↔ n ≤ 1 ∨ k ≤ 8 ∨ k = 10 ∨ k = 11) ∧
    (OnFrontier (directCost (ksPiniAdd n k)) S ↔ n ≤ 1 ∨ k ≤ 1) ∧
    (OnFrontier (directCost (compactAdd n k)) S ↔ n ≤ 1 ∨ k ≤ 1 ∨ k = 3 ∨ 8 ≤ k) := by
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · obtain ⟨ag,aw⟩ := carryAdd_cost_small n k hs
    obtain ⟨bg,bw⟩ := ksPiniAdd_cost_small n k hs
    obtain ⟨cg,cw⟩ := compactAdd_cost_small n k hs
    simp [directCosts, directCost, OnFrontier, Dominates, ag, aw, bg, bw, cg, cw]
    omega
  have g := compactAdd_size_lt_carryAdd_iff n k
  have w := carryAdd_randCount_lt_compact_iff n k
  have h := (compactAdd_size_lt_ksPiniAdd_iff n k).mpr (by omega)
  have t : k = 3 → (carryAdd n k).size = (compactAdd n k).size := by
    rintro rfl
    rw [(carryAdd_cost n 3 (by omega) (by decide)).1,
      (compactAdd_cost n 3 (by omega) (by decide)).1, show ksRounds 3 = 1 by decide]
    omega
  have e := compactAdd_randCount n k
  have l := compactAdd_randCount_lt_carryAdd_iff n k
  simp [directCosts, directCost, OnFrontier, Dominates]
  omega

/-- Cost pair of the gate minimizer over the nine two-share networks. -/
def twoGateCost (k : ℕ) := ((twoGateAdder k).gates, (twoGateAdder k).rands)

private theorem join_frontier (p x : ℕ × ℕ) (ps : List (ℕ × ℕ)) (h : x ∈ ps) :
    OnFrontier x (p :: ps) ↔ OnFrontier x ps ∧ ¬ Dominates p x := by
  simp [OnFrontier, h, and_comm]

private theorem two_words (k : ℕ) :
    ((twoGateAdder k).rands < (carryAdd 2 k).randCount ↔ 4 ≤ k) ∧
    (k ≤ 3 → (carryAdd 2 k).randCount ≤ (twoGateAdder k).rands) := by
  rw [(twoGateAdder_cost k).2]
  by_cases hk : 2 ≤ k
  · rw [(carryAdd_two_cost k hk).2]
    split <;> omega
  rw [(carryAdd_cost_small 2 k (.inl (by omega))).2]
  split <;> omega

/-- Exact frontier after adding the gate-minimizing conversion pair.
It uses the one-word output conversion through width 26. -/
theorem two_frontier (k : ℕ) :
    let S := twoGateCost k :: directCosts 2 k
    (OnFrontier (directCost (carryAdd 2 k)) S ↔ k ≤ 4) ∧
    (OnFrontier (directCost (ksPiniAdd 2 k)) S ↔ k ≤ 1) ∧
    (OnFrontier (directCost (compactAdd 2 k)) S ↔ k ≤ 1 ∨ k = 3 ∨ k = 16 ∨ k = 17 ∨ 21 ≤ k) ∧
    (OnFrontier (twoGateCost k) S ↔ 4 ≤ k) := by
  obtain ⟨a,b,c⟩ := direct_frontier 2 k
  obtain ⟨g,h,_,_,r⟩ := twoAdder_vs_compact k
  unfold GateWidths at g h
  have gc := (twoAdder_vs_carryAdd k).1
  have wc := two_words k
  have wp := compactAdd_randCount 2 k
  have hc : k ≤ 4 → (carryAdd 2 k).size < (twoGateAdder k).gates := by
    intro hl
    rw [(twoGateAdder_cost k).1, ksRounds_small k (by omega)]
    by_cases hk : 2 ≤ k
    · rw [(carryAdd_two_cost k hk).1]
      split_ifs <;> omega
    rw [(carryAdd_cost_small 2 k (.inl (by omega))).1]
    split_ifs <;> omega
  have hp : k ≤ 1 → (ksPiniAdd 2 k).size < (twoGateAdder k).gates := by
    intro hk
    rw [(ksPiniAdd_cost_small 2 k (.inl hk)).1, (twoGateAdder_cost k).1]
    omega
  dsimp only
  rw [join_frontier _ _ _ (by simp [directCosts]), a,
    join_frontier _ _ _ (by simp [directCosts]), b,
    join_frontier _ _ _ (by simp [directCosts]), c]
  simp [OnFrontier, directCosts, twoGateCost, directCost, Dominates]
  omega

/-- Cost pair of the network that minimizes words and uses the Goubin conversions. -/
def twoWordCost (k : ℕ) := ((goubinAdder k).gates, (goubinAdder k).rands)

private theorem word_gates (k : ℕ) :
    (goubinAdder k).gates = 16 + (10 + 5 * (k - 1)) := by
  change (convAdder (Conv.ofCircuit (goubinB2AOneRand k))
    (Conv.ofCircuit (goubinA2BOneRand k))).gates = _
  rw [convAdder_gates, Conv.ofCircuit_gates, Conv.ofCircuit_gates,
    goubinB2AOneRand_size, goubinA2BOneRand_size_all]

/-- Each of the nine cost pairs equals one of the two representatives
or is dominated by one of them. -/
theorem two_representatives {k : ℕ} {B A : ConvCircuit 2 k} (hb : TwoB B) (ha : TwoA A) :
    let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
    let x := (N.gates, N.rands)
    x = twoGateCost k ∨ x = twoWordCost k ∨
      Dominates (twoGateCost k) x ∨ Dominates (twoWordCost k) x := by
  have ⟨g,w⟩ := hb.cost
  dsimp only
  rw [convAdder_gates, convAdder_rands, Conv.ofCircuit_gates, Conv.ofCircuit_gates,
    Conv.ofCircuit_rands, Conv.ofCircuit_rands, w]
  simp only [twoGateCost, twoWordCost, Dominates, Prod.mk.injEq,
    (twoGateAdder_cost k).1, (twoGateAdder_cost k).2, word_gates, goubinAdder_rands]
  rcases ha with rfl | rfl | rfl
  · rw [goubinA2BOneRand_size_all, goubinA2BOneRand_randCount]
    omega
  · rw [evenA2B_size_all, PINIConv.evenA2B_randCount]
    omega
  rw [PINIConv.logA2B_size, PINIConv.logA2B_randCount]
  split <;> omega

/-- Adding the word minimizer preserves the frontier of the other four
choices. From width 27 it contributes a distinct nondominated cost pair. -/
theorem two_frontier_both (k : ℕ) :
    let S := twoWordCost k :: twoGateCost k :: directCosts 2 k
    (OnFrontier (directCost (carryAdd 2 k)) S ↔ k ≤ 4) ∧
    (OnFrontier (directCost (ksPiniAdd 2 k)) S ↔ k ≤ 1) ∧
    (OnFrontier (directCost (compactAdd 2 k)) S ↔ k ≤ 1 ∨ k = 3 ∨ k = 16 ∨ k = 17 ∨ 21 ≤ k) ∧
    (OnFrontier (twoGateCost k) S ↔ 4 ≤ k) ∧
    (OnFrontier (twoWordCost k) S ↔ 4 ≤ k) ∧
    (twoGateCost k = twoWordCost k ↔ k ≤ 26) := by
  obtain ⟨a,b,c,d⟩ := two_frontier k
  dsimp only
  rw [join_frontier _ _ _ (by simp [directCosts]), a,
    join_frontier _ _ _ (by simp [directCosts]), b,
    join_frontier _ _ _ (by simp [directCosts]), c,
    join_frontier _ _ _ (by simp), d]
  have h := logA2B_lt_goubinOne_iff k
  rw [PINIConv.logA2B_size, goubinA2BOneRand_size_all] at h
  have hg := (twoAdder_vs_compact k).2.1
  rw [(twoGateAdder_cost k).1] at hg
  unfold GateWidths at hg
  have hw := (twoAdder_vs_compact k).2.2.2.1
  rw [goubinAdder_rands] at hw
  have wp := compactAdd_randCount 2 k
  have hp : k ≤ 1 → (ksPiniAdd 2 k).size = 2 := fun hk =>
    (ksPiniAdd_cost_small 2 k (.inl hk)).1
  have hc : (carryAdd 2 k).randCount = if k ≤ 1 then 0 else k := by
    split
    next hl => exact (carryAdd_cost_small 2 k (.inl hl)).2
    exact (carryAdd_two_cost k (by omega)).2
  have gc : k ≤ 4 → (carryAdd 2 k).size < 16 + (10 + 5 * (k - 1)) := by
    intro hl
    by_cases hk : 2 ≤ k
    · rw [(carryAdd_two_cost k hk).1]
      omega
    rw [(carryAdd_cost_small 2 k (.inl (by omega))).1]
    omega
  have wc : 3 < (carryAdd 2 k).randCount ↔ 4 ≤ k := by rw [hc]; split <;> omega
  simp [OnFrontier, directCosts, twoGateCost, twoWordCost, directCost, Dominates,
    word_gates, goubinAdder_rands, (twoGateAdder_cost k).1, (twoGateAdder_cost k).2]
  split_ifs <;> omega

end Masking.PINIJoined
