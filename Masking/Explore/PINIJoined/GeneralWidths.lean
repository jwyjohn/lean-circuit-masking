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

/-- Among the 36 paths the best fixed input and the sparse output realize
every strict saving over the compact sum, separately for gates and words. -/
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

/-- The minimizing return changes from `xorRecA2B` to `sparseRecA2B`.
Each operand contributes the difference of the B2A minima. Both total
savings are positive exactly for at least two shares. -/
theorem general_gains (n k m : ℕ) :
    let b := min (min (bczGates n) (coronGates n)+1) (piniRecB2A n k).size
    let w := min (bczRand n) (piniRecB2A n k).randCount
    pathGates n k m = generalGates n k m + (m+1)*(inputGates n k-b) +
      2*Direct.pairCount n + Direct.leftCount n ∧
    pathWords n k m = generalWords n k m + (m+1)*(inputWords n k-w) + Direct.pairCount n ∧
    (generalGates n k m < pathGates n k m ↔ 2 ≤ n) ∧
    (generalWords n k m < pathWords n k m ↔ 2 ≤ n) := by
  obtain ⟨⟨⟨B,hb,g⟩,_⟩,⟨⟨A,ha,r⟩,_⟩⟩ := input_minima n k
  obtain ⟨⟨_,lg⟩,⟨_,lw⟩⟩ := Price.b2a_minima n k
  have a := Nat.mul_le_mul_left (m+1) (lg ⟨B,.inl hb,g⟩)
  have c := Nat.mul_le_mul_left (m+1) (lw ⟨A,.inl ha,r⟩)
  by_cases hn : 2 ≤ n
  · have := (Direct.pair_pos n).2 hn
    obtain ⟨s,t⟩ := sparse_gap n k
    dsimp only [pathGates,pathWords,generalGates,generalWords]
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have l := leaf_costs (n := n) (by omega) k m
  have v := general_leaf_costs (n := n) (by omega) k m
  simp only [Prod.mk.injEq] at l v
  have z : Direct.pairCount n = 0 ∧ Direct.leftCount n = 0 := by
    have e := Direct.pair_partition n
    rw [Direct.tree_pairs,show n-1 = 0 by omega,mul_zero] at e
    omega
  have g₀ : inputGates n k = 0 ∧ inputWords n k = 0 := by
    have u := leaf_costs (n := n) (by omega) k 0
    simp only [Prod.mk.injEq,pathGates,pathWords,zero_add,one_mul,zero_mul] at u
    omega
  simp [l.1,l.2,v.1,v.2,g₀.1,g₀.2,z.1,z.2,hn]

/-- First width for a tie or a saving in gates at `n,m ≥ 2`. -/
def gateMatch (n m : ℕ) :=
  firstWidth (m*(7*n^2)) (m*(7*n^2-2*n)-treeGateStep n)
    ((m+1)*(min (bczGates n) (coronGates n)+1)+m*n+(sparseRecA2B n 1).size-1)

/-- First width for a tie or a saving in words at `n,m ≥ 2`. -/
def wordMatch (n m : ℕ) :=
  let p := 3*(n*(n-1)/2)
  firstWidth (m*p) (m*p-treeWordStep n) ((m+1)*bczRand n+(sparseRecA2B n 1).randCount-1)

/-- The first weak saving uses a one-unit reduction of the constant
in the strict test. Both constants are positive at two or more shares. -/
theorem general_match (hn : 2 ≤ n) (k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m ≤ D.net.gates ↔ 2 ≤ m ∧ gateMatch n m ≤ k) ∧
    (generalWords n k m ≤ D.net.rands ↔ 2 ≤ m ∧ wordMatch n m ≤ k) := by
  dsimp only
  rw [(directSum_cost _ _).1,(directSum_cost _ _).2]
  by_cases hm : 2 ≤ m
  case neg =>
    rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
    · have := Price.b2a_positive n k hn
      simp only [generalGates,generalWords,zero_mul,one_mul,zero_add]
      omega
    have := (compact_vs_general n k).1.mpr hn
    have := (compact_vs_general n k).2.mpr hn
    simp only [one_mul]
    omega
  have h := compact_vs_sparse hn k
  have x := Nat.mul_le_mul_left m h.2.2.1.le
  have y := Nat.mul_le_mul_left m h.2.2.2.le
  have w := (Price.b2a_positive n k hn).2
  have z : 0 < (m+1)*bczRand n := Nat.mul_pos (by omega) (by omega)
  have p : 0 < (m+1)*(min (bczGates n) (coronGates n)+1) := by positivity
  have hg := lt_of_lt_of_le (tree_steps_lt hn).1 (Nat.mul_le_mul_right _ hm)
  have hw := lt_of_lt_of_le (tree_steps_lt hn).2 (Nat.mul_le_mul_right _ hm)
  rw [generalGates,generalWords,mul_min,mul_min,Nat.succ_mul _ (piniRecB2A n k).size,
    Nat.succ_mul _ (piniRecB2A n k).randCount,gateMatch,wordMatch,firstWidth_tree hg,
    firstWidth_tree hw]
  by_cases hk : 2 ≤ k
  · have e : 3 * ksRounds k * (n*(n-1)/2) =
        3*(n*(n-1)/2) + (ksRounds k-1) * (3*(n*(n-1)/2)) := by
      rw [Nat.mul_right_comm,mul_ksRounds]
    rw [(compactAdd_cost n k hn hk).1,(compactAdd_cost n k hn hk).2,e,
      (sparse_affine n k).1,(sparse_affine n k).2]
    rw [(compactAdd_cost n k hn hk).1] at x
    rw [(compactAdd_cost n k hn hk).2,e] at y
    omega
  obtain ⟨e,f⟩ := compactAdd_cost_small n k (.inl (by omega))
  rw [e,f,mul_zero]
  rw [e] at x
  omega

private theorem compare_change {a b c : ℕ} (h : a < b) :
    compare a c ≠ compare b c ↔ a ≤ c ∧ c ≤ b := by
  cases x : compare a c <;> cases y : compare b c <;>
    simp only [compare_lt_iff_lt,compare_eq_iff_eq,compare_gt_iff_gt] at x y <;>
    simp <;> omega

/-- All changes in the three-way comparison, including entry into a tie
and departure from a tie. The upper endpoint uses the old strict test. -/
theorem comparison_changes (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (compare (generalGates n k m) D.net.gates ≠ compare (pathGates n k m) D.net.gates ↔
      2 ≤ n ∧ 2 ≤ m ∧ gateMatch n m ≤ k ∧ k < gateWidth n m) ∧
    (compare (generalWords n k m) D.net.rands ≠ compare (pathWords n k m) D.net.rands ↔
      2 ≤ n ∧ 2 ≤ m ∧ wordMatch n m ≤ k ∧ k < wordWidth n m) := by
  dsimp only
  by_cases hn : 2 ≤ n
  · obtain ⟨_,_,g,w⟩ := general_gains n k m
    obtain ⟨a,b⟩ := general_match hn k m
    obtain ⟨c,d⟩ := width_criterion n k m
    rw [compare_change (g.mpr hn),compare_change (w.mpr hn),a,b,
      ← not_lt (a := pathGates n k m),← not_lt (a := pathWords n k m),c,d]
    omega
  have h : n ≤ 1 := by omega
  obtain ⟨a,b⟩ := Prod.mk.inj (general_leaf_costs h k m)
  obtain ⟨c,d⟩ := Prod.mk.inj (leaf_costs h k m)
  simp [a,b,c,d,hn]

end Masking.PINIJoined
