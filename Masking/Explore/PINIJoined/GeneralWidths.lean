/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.GeneralPaths

/-!
# Widths and lengths for the 36 paths

Only the width-independent inputs can produce savings. Replacing
the output changes the fixed costs by a width-independent amount.
The two slopes stay the same.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIMixed

variable {n k m : ℕ}

/-- Removing refreshes and zero operands saves the same amount at every width. -/
theorem sparse_gap (n k : ℕ) :
    (sparseRecA2B n k).size + (2*Direct.pairCount n + Direct.leftCount n) =
      (xorRecA2B n k).size ∧
    (sparseRecA2B n k).randCount + Direct.pairCount n = (xorRecA2B n k).randCount := by
  have := sparseRecA2B_savings n k
  have := piniRecA2B_savings n k
  omega

/-- The sparse tree has the same increments as the XOR tree. -/
theorem sparse_affine (n k : ℕ) :
    (sparseRecA2B n k).size = (sparseRecA2B n 1).size + (ksRounds k-1)*treeGateStep n ∧
    (sparseRecA2B n k).randCount =
      (sparseRecA2B n 1).randCount + (ksRounds k-1)*treeWordStep n := by
  have := sparse_gap n k
  have := sparse_gap n 1
  have := xorRecA2B_affine n k
  have w := (xorRecA2B_savings n 1).2
  rw [recA2B_randCount] at w
  omega

/-- At any length the best fixed input and the sparse output realize
every strict saving over the compact sum. -/
theorem general_savings (n k m : ℕ) :
    let S := convSum (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (sparseRecA2B n k)) m
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ↔ S.net.gates < D.net.gates) ∧
    (generalWords n k m < D.net.rands ↔ S.net.rands < D.net.rands) := by
  dsimp only
  rw [generalGates, generalWords, (convSum_cost _ _ _).1, (convSum_cost _ _ _).2,
    (prefixB_cell n k).gates, (prefixB_cell n k).rands, Conv.ofCircuit_gates,
    Conv.ofCircuit_rands, (directSum_cost _ _).1, (directSum_cost _ _).2, mul_min, mul_min]
  by_cases hn : 2 ≤ n
  · have h := compact_vs_sparse hn k
    have := Nat.mul_le_mul_left m h.2.2.1.le
    have := Nat.mul_le_mul_left m h.2.2.2.le
    rw [Nat.succ_mul _ (piniRecB2A n k).size, Nat.succ_mul _ (piniRecB2A n k).randCount]
    omega
  rw [(compactAdd_cost_small n k (.inr (by omega))).1,
    (compactAdd_cost_small n k (.inr (by omega))).2, mul_zero]
  omega

/-- Least number of additions for a gate saving when the marginal cost permits one. -/
def generalGateLength (n k : ℕ) :=
  let b := min (bczGates n) (coronGates n) + 1
  (b + (sparseRecA2B n k).size) / (compactGates n k - (b+n)) + 1

/-- Least number of additions for a word saving when the marginal cost permits one. -/
def generalWordLength (n k : ℕ) :=
  (bczRand n + (sparseRecA2B n k).randCount) / (prefixAddWords n k - bczRand n) + 1

/-- The two strict length thresholds include the exact conditions for existence. -/
theorem general_lengths (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ↔ 2 ≤ n ∧
      gateStart n (min (bczGates n) (coronGates n) + 1) ≤ k ∧ generalGateLength n k ≤ m) ∧
    (generalWords n k m < D.net.rands ↔ 2 ≤ n ∧
      wordStart n (bczRand n) ≤ k ∧ generalWordLength n k ≤ m) := by
  have h := convSum_vs_compact (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (sparseRecA2B n k)) m
  rw [(prefixB_cell n k).gates, (prefixB_cell n k).rands] at h
  exact ⟨(general_savings n k m).1.trans h.1, (general_savings n k m).2.trans h.2⟩

/-- The width at which some length saves a resource is unchanged by the new circuits. -/
theorem general_exists_saving_iff (n k : ℕ) :
    ((∃ m, generalGates n k m < (directSum (compactAdd n k) m).net.gates) ↔
      2 ≤ n ∧ gateStart n (min (bczGates n) (coronGates n) + 1) ≤ k) ∧
    ((∃ m, generalWords n k m < (directSum (compactAdd n k) m).net.rands) ↔
      2 ≤ n ∧ wordStart n (bczRand n) ≤ k) := by
  have he (z : ℕ) : ∃ x, z ≤ x := ⟨z, le_rfl⟩
  simp only [(general_lengths n k _).1, (general_lengths n k _).2, exists_and_left,
    he, and_true, iff_self, and_self]

/-- First gate saving width among the 36 pairs for `n,m ≥ 2`. -/
def generalGateWidth (n m : ℕ) :=
  firstWidth (m*(7*n^2)) (m*(7*n^2-2*n)-treeGateStep n)
    ((m+1)*(min (bczGates n) (coronGates n) + 1) + m*n + (sparseRecA2B n 1).size)

/-- First word saving width among the 36 pairs for `n,m ≥ 2`. -/
def generalWordWidth (n m : ℕ) :=
  let p := 3*(n*(n-1)/2)
  firstWidth (m*p) (m*p-treeWordStep n) ((m+1)*bczRand n + (sparseRecA2B n 1).randCount)

/-- Exact saving widths for every length and share count, including the leaf cases. -/
theorem general_fixed_length_widths (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ↔ 2 ≤ n ∧ 2 ≤ m ∧ generalGateWidth n m ≤ k) ∧
    (generalWords n k m < D.net.rands ↔ 2 ≤ n ∧ 2 ≤ m ∧ generalWordWidth n m ≤ k) := by
  dsimp only
  rw [(directSum_cost _ _).1, (directSum_cost _ _).2]
  by_cases hn : 2 ≤ n
  case neg =>
    have h : n ≤ 1 := by omega
    have := Prod.mk.inj (general_leaf_costs h k m)
    rw [(compactAdd_cost_small n k (.inr h)).1, (compactAdd_cost_small n k (.inr h)).2, mul_zero]
    omega
  by_cases hm : 2 ≤ m
  case neg =>
    rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
    · simp
    obtain ⟨g,w⟩ := compact_vs_general n k
    have := g.mpr hn
    have := w.mpr hn
    simp only [one_mul]
    omega
  obtain ⟨g,w⟩ := tree_steps_lt hn
  have hg := lt_of_lt_of_le g (Nat.mul_le_mul_right _ hm)
  have hw := lt_of_lt_of_le w (Nat.mul_le_mul_right _ hm)
  rw [← (directSum_cost _ _).1, ← (directSum_cost _ _).2, (general_savings n k m).1,
    (general_savings n k m).2, (directSum_cost _ _).1, (directSum_cost _ _).2,
    (convSum_cost _ _ _).1, (convSum_cost _ _ _).2, (prefixB_cell n k).gates,
    (prefixB_cell n k).rands, Conv.ofCircuit_gates, Conv.ofCircuit_rands,
    generalGateWidth, generalWordWidth, firstWidth_tree hg, firstWidth_tree hw]
  by_cases hk : 2 ≤ k
  · have e : 3 * ksRounds k * (n*(n-1)/2) =
        3*(n*(n-1)/2) + (ksRounds k-1) * (3*(n*(n-1)/2)) := by
      rw [Nat.mul_right_comm, mul_ksRounds]
    rw [(compactAdd_cost n k hn hk).1, (compactAdd_cost n k hn hk).2, e,
      (sparse_affine n k).1, (sparse_affine n k).2]
    simp only [hn,hm,hk,true_and,Nat.add_assoc]
  rw [(compactAdd_cost_small n k (.inl (by omega))).1,
    (compactAdd_cost_small n k (.inl (by omega))).2, mul_zero]
  omega

/-- A strict saving is new exactly between the two respective width thresholds.
The previous comparison may have been a tie. -/
theorem changed_winner (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ∧ D.net.gates ≤ pathGates n k m ↔
      2 ≤ n ∧ 2 ≤ m ∧ generalGateWidth n m ≤ k ∧ k < gateWidth n m) ∧
    (generalWords n k m < D.net.rands ∧ D.net.rands ≤ pathWords n k m ↔
      2 ≤ n ∧ 2 ≤ m ∧ generalWordWidth n m ≤ k ∧ k < wordWidth n m) := by
  obtain ⟨g,w⟩ := general_fixed_length_widths n k m
  obtain ⟨a,b⟩ := width_criterion n k m
  dsimp only
  rw [g,w,← not_lt (a := pathGates n k m),← not_lt (a := pathWords n k m),a,b]
  omega

end Masking.PINIJoined
