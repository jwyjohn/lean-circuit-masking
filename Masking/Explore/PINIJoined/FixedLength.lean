/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINIConv.RecWidth
public import Masking.Explore.PINIConv.DirectBounds

/-!
# Exact first widths at a fixed sum length

For fixed `n ≥ 2`, the increment of `xorRecA2B` per extra round is less
than twice the large-branch increment of `compactAdd` in each resource.
Thus even a three-operand sum can save both resources at large widths.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv Filter

/-- Gate increment for one further round across the whole balanced XOR tree. -/
def treeGateStep := Rec.treeSum (fun i => 7*i^2 - 2*i)

/-- Random word increment for one further round across the whole balanced tree. -/
def treeWordStep := Rec.treeSum (fun i => 3*(i*(i-1)/2))

/-- Both per-round increments in terms of the pair and share sums. -/
theorem tree_steps_eq (n : ℕ) :
    treeGateStep n = 14 * Direct.pairCount n + 5 * Direct.mass n ∧
    treeWordStep n = 3 * Direct.pairCount n := by
  unfold treeGateStep treeWordStep
  rw [Direct.tree_poly 14 5 0, Direct.tree_poly 3 0 0]
  · simp
  · intro i
    simp
  · intro i
    have := Rec.pairs i
    omega

/-- For `n ≥ 2` the XOR A2B increment is less than two compact increments. -/
theorem tree_steps_lt {n : ℕ} (hn : 2 ≤ n) :
    treeGateStep n < 2 * (7*n^2 - 2*n) ∧
    treeWordStep n < 2 * (3*(n*(n-1)/2)) := by
  obtain ⟨g,w⟩ := tree_steps_eq n
  have := Direct.squares n
  have h := Direct.pair_partition n
  rw [Direct.tree_pairs, Nat.mul_sub, Nat.mul_one, ← pow_two] at h
  have : n / 2 ≤ Direct.leftCount n := by
    rw [← Direct.tree_left, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  have := Rec.pairs n
  omega

/-- Both costs of the return conversion are affine in the number of extra rounds. -/
theorem xorRecA2B_affine (n k : ℕ) :
    (xorRecA2B n k).size = (xorRecA2B n 1).size + (ksRounds k - 1) * treeGateStep n ∧
    (xorRecA2B n k).randCount =
      recA2BRand n 1 + (ksRounds k - 1) * treeWordStep n := by
  obtain ⟨g,w⟩ := tree_steps_eq n
  rw [← (piniRecA2B_savings n k).1, ← (piniRecA2B_savings n 1).1,
    ← (piniRecA2B_savings n k).2.2.1, ← recA2B_randCount,
    ← (piniRecA2B_savings n 1).2.2.2, g, w]
  simp only [piniRecA2B_size_eq, piniRecA2B_randCount_eq, show ksRounds 1 = 1 by decide]
  rw [← Nat.sub_add_cancel (one_le_ksRounds k), Nat.add_sub_cancel]
  constructor <;> ring

/-- For `n ≥ 2`, extra gates in a balanced XOR B2A for one further round. The final
addition at the root follows the balanced A2B. -/
def xorInputStep (n : ℕ) := treeGateStep n + (7*n^2 - 2*n)

private theorem gate_step_le (n : ℕ) :
    treeGateStep n ≤ Rec.treeSum (fun i => 9*i^2 - 3*i) n := by
  unfold treeGateStep
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split _ hn, Rec.treeSum_split (fun i => 9*i^2 - 3*i) hn]
      have : n ≤ n^2 := Nat.le_self_pow (by decide) _
      exact Nat.add_le_add (Nat.add_le_add (ih _ (by omega)) (ih _ (by omega))) (by omega)
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

/-- For `n ≥ 2`, each balanced input conversion adds at least twice the cost of
one more compact round. The XOR variant saves gates and ties in words. -/
theorem balanced_input_steps {n : ℕ} (hn : 2 ≤ n) :
    2 * (7*n^2 - 2*n) ≤ xorInputStep n ∧ xorInputStep n < Rec.gateStep n ∧
    Rec.randStep n = treeWordStep n + 3*(n*(n-1)/2) ∧
    2 * (3*(n*(n-1)/2)) ≤ Rec.randStep n := by
  have h := gate_step_le n
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have g : 7*n^2 - 2*n ≤ treeGateStep n := by
    rw [treeGateStep, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  have w : 3*(n*(n-1)/2) ≤ treeWordStep n := by
    rw [treeWordStep, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  rw [xorInputStep, Rec.gateStep, Rec.randStep, Rec.step, Rec.step, ite_eq_left hn,
    ite_eq_left hn, ← treeWordStep]
  omega

/-- For `n ≥ 2`, exact costs of both balanced B2A circuits as functions of the number
of rounds after the first. The two tape lengths agree at every width. -/
theorem balanced_input_affine {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (xorRecB2A n k).size = (xorRecB2A n 1).size + (ksRounds k - 1) * xorInputStep n ∧
    (recB2A n k).size = (recB2A n 1).size + (ksRounds k - 1) * Rec.gateStep n ∧
    (xorRecB2A n k).randCount = (recB2A n k).randCount ∧
    (recB2A n k).randCount = (recB2A n 1).randCount + (ksRounds k - 1) * Rec.randStep n := by
  refine ⟨?_, ?_, (xorRecB2A_savings n k).2, ?_⟩
  · have h := (xorRecA2B_affine n k).1
    rw [xorRecA2B, xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1,
      (Rec.Adder.a2b_spec (xorRefreshAdder_sound 1) n).2.1] at h
    have g := xor_merge_cost n k
    have g₁ := xor_merge_cost n 1
    rw [Rec.Adder.nodeGates] at g g₁
    rw [show ksRounds 1 = 1 by decide, Nat.sub_self, zero_mul] at g₁
    rw [xorRecB2A, xorRecB2A, (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.1,
      (Rec.Adder.b2a_spec (xorRefreshAdder_sound 1) n).2.1, Rec.Adder.b2aGates,
      Rec.Adder.b2aGates, ite_eq_left hn, ite_eq_left hn, xorInputStep, Nat.mul_add]
    omega
  · rw [recB2A_size, recB2A_size, Rec.gate_affine n k]
  · rw [recB2A_randCount, recB2A_randCount, Rec.rand_affine n k]

/-- First width for gate savings among the fifteen paths for `n,m ≥ 2`. -/
def gateWidth (n m : ℕ) :=
  firstWidth (m * (7*n^2)) (m * (7*n^2 - 2*n) - treeGateStep n)
    ((m+1) * (min (bczGates n) (coronGates n) + 1) + m*n + (xorRecA2B n 1).size)

/-- First width for word savings among the fifteen paths for `n,m ≥ 2`. -/
def wordWidth (n m : ℕ) :=
  let p := 3*(n*(n-1)/2)
  firstWidth (m*p) (m*p - treeWordStep n) ((m+1)*bczRand n + recA2BRand n 1)

private theorem move_step (i s a d m r : ℕ) (h : a ≤ m*s) :
    i + r*a < m*(d + r*s) ↔ i < m*d + r*(m*s-a) := by
  rw [Nat.mul_add, Nat.mul_left_comm m r, Nat.mul_sub]
  have := Nat.mul_le_mul_left r h
  omega

/-- Invert the strict comparison of a fixed cost and a return tree
against `m` additions when the latter have the larger total increment. -/
theorem firstWidth_tree {m s a : ℕ} (h : a < m*s) (i d k : ℕ) :
    firstWidth (m*d) (m*s-a) i ≤ k ↔
      2 ≤ k ∧ i + (ksRounds k-1)*a < m*(d + (ksRounds k-1)*s) := by
  rw [firstWidth_le_iff (Nat.sub_pos_of_lt h), move_step _ _ _ _ _ _ h.le]

/-- First saving widths for both minima among the fifteen paths for `n,m ≥ 2`. -/
theorem fixed_length_widths {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (k : ℕ) :
    let D := directSum (compactAdd n k) m
    (pathGates n k m < D.net.gates ↔ gateWidth n m ≤ k) ∧
    (pathWords n k m < D.net.rands ↔ wordWidth n m ≤ k) := by
  obtain ⟨g,w⟩ := tree_steps_lt hn
  have hg := lt_of_lt_of_le g (Nat.mul_le_mul_right _ hm)
  have hw := lt_of_lt_of_le w (Nat.mul_le_mul_right _ hm)
  obtain ⟨pg,pw⟩ := path_savings n k m
  dsimp only
  rw [pg, pw, (directSum_cost _ _).1, (directSum_cost _ _).2, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, (prefixB_cell n k).gates, (prefixB_cell n k).rands,
    Conv.ofCircuit_gates, Conv.ofCircuit_rands, gateWidth, wordWidth,
    firstWidth_le_iff (Nat.sub_pos_of_lt hg), firstWidth_le_iff (Nat.sub_pos_of_lt hw)]
  by_cases hk : 2 ≤ k
  · obtain ⟨dg,dw⟩ := compactAdd_cost n k hn hk
    have e : 3 * ksRounds k * (n*(n-1)/2) =
        3*(n*(n-1)/2) + (ksRounds k-1) * (3*(n*(n-1)/2)) := by
      rw [Nat.mul_right_comm, mul_ksRounds]
    rw [dg, dw, e, (xorRecA2B_affine n k).1, (xorRecA2B_affine n k).2,
      and_iff_right hk, and_iff_right hk, ← Nat.add_assoc _ _ ((ksRounds k - 1) * treeGateStep n),
      ← Nat.add_assoc _ _ ((ksRounds k - 1) * treeWordStep n)]
    exact ⟨move_step _ _ _ _ _ _ hg.le, move_step _ _ _ _ _ _ hw.le⟩
  obtain ⟨dg,dw⟩ := compactAdd_cost_small n k (.inl (by omega))
  rw [dg,dw,Nat.mul_zero]
  omega

/-- At fixed `n ≥ 2`, two additions suffice for all sufficiently large
widths. The same width threshold works for every larger sum. -/
theorem paths_eventually_lt {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ k in atTop, ∀ m, 2 ≤ m →
      pathGates n k m < (directSum (compactAdd n k) m).net.gates ∧
      pathWords n k m < (directSum (compactAdd n k) m).net.rands := by
  filter_upwards [eventually_ge_atTop (gateWidth n 2), eventually_ge_atTop (wordWidth n 2)]
    with k hg hw
  obtain ⟨g,w⟩ := fixed_length_widths hn (m := 2) le_rfl k
  have G := (path_savings n k 2).1.mp (g.mpr hg)
  have W := (path_savings n k 2).2.mp (w.mpr hw)
  intro m hm
  rw [(path_savings n k m).1, (path_savings n k m).2]
  rw [(convSum_lt_directSum_iff _ _ _ _).1] at G ⊢
  rw [(convSum_lt_directSum_iff _ _ _ _).2] at W ⊢
  exact ⟨⟨G.1, G.2.trans hm⟩, ⟨W.1, W.2.trans hm⟩⟩

/-- At most one share gives identical direct and minimum path costs. -/
theorem leaf_costs {n : ℕ} (hn : n ≤ 1) (k m : ℕ) :
    (pathGates n k m, pathWords n k m) = (m*n, 0) := by
  have leaf : n < 2 := by omega
  have s := Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n
  have t := Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n
  rw [pathGates, pathWords, inputGates, inputWords, (xorRecA2B_savings n k).2,
    recA2B_randCount, xorRecB2A, s.2.1, Rec.Adder.b2aGates, xorRecA2B, t.2.1,
    recB2ARand, recA2BRand]
  simp [not_le.mpr leaf, Rec.treeSum_leaf _ leaf]

/-- The strict saving intervals for the fifteen paths include all boundary cases. -/
theorem width_criterion (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (pathGates n k m < D.net.gates ↔ 2 ≤ n ∧ 2 ≤ m ∧ gateWidth n m ≤ k) ∧
    (pathWords n k m < D.net.rands ↔ 2 ≤ n ∧ 2 ≤ m ∧ wordWidth n m ≤ k) := by
  by_cases h : 2 ≤ n ∧ 2 ≤ m
  · simpa only [h.1, h.2, true_and] using fixed_length_widths h.1 h.2 k
  dsimp only
  rw [(directSum_cost _ _).1, (directSum_cost _ _).2]
  by_cases hn : 2 ≤ n
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp
    have := compact_lt_minima hn k
    simp only [one_mul]
    omega
  have hl : n ≤ 1 := by omega
  have := Prod.mk.inj (leaf_costs hl k m)
  rw [(compactAdd_cost_small n k (.inr hl)).1, (compactAdd_cost_small n k (.inr hl)).2, mul_zero]
  omega

/-- Above any two cutoffs, one pair saves both resources for all sums of three or more words. -/
theorem no_uniform_share_threshold (N K : ℕ) :
    ∃ n ≥ N, ∃ k ≥ K, ∀ m, 2 ≤ m →
      let D := directSum (compactAdd n k) m
      let S := convSum (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (xorRecA2B n k)) m
      S.net.gates < D.net.gates ∧ S.net.rands < D.net.rands := by
  let n := max N 2
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop K).and
    (paths_eventually_lt (n := n) (le_max_right _ _))).exists
  refine ⟨n, le_max_left _ _, k, hk, fun m hm => ?_⟩
  exact ⟨(path_savings n k m).1.mp (h m hm).1, (path_savings n k m).2.mp (h m hm).2⟩

/-- Repeated ARX rounds save a resource exactly for a positive round count
and a strict saving in that resource for one addition. -/
theorem rounds_iff {n k r : ℕ} (c : AddCircuit n k) (B A : Conv n k)
    (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let D := directRounds c a b key m
    let S := arxRounds B A a b key m
    (S.net.gates < D.net.gates ↔ 0 < m ∧ (convAdder B A).gates < c.size) ∧
    (S.net.rands < D.net.rands ↔ 0 < m ∧ (convAdder B A).rands < c.randCount) := by
  dsimp only
  rw [arxRounds_gates, arxRounds_rands, (directRounds_cost _ _ _ _ _).1,
    (directRounds_cost _ _ _ _ _).2, convAdder_gates, convAdder_rands]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.mul_lt_mul_left (Nat.succ_pos m), Nat.mul_lt_mul_left (Nat.succ_pos m)]
    omega

end Masking.PINIJoined
