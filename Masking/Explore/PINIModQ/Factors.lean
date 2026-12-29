/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Levels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Limiting ratios for the modular circuits

The numerator counts gates or words for the modular circuit.
The denominator uses the corresponding circuit for addition of words.
The limits in the share count include all intermediate tree sizes.
-/

@[expose] public section

namespace Masking.PINIModQ

open Filter Topology PINIConv PINIJoined

/-- The ratio of two natural costs tends to the real number `a`. -/
def CostFactor (f g : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun i => (f i : ℝ) / (g i : ℝ)) atTop (𝓝 a)

private structure Scale (x y z : ℕ → ℝ) : Prop where
  pos : ∀ᶠ i in atTop, 0 < x i
  left : Tendsto (fun i => y i / x i) atTop (𝓝 0)
  right : Tendsto (fun i => z i / x i) atTop (𝓝 0)

private theorem Scale.limit {x y z : ℕ → ℝ} (s : Scale x y z)
    {f : ℕ → ℕ} {a b c : ℝ}
    (h : ∀ i, 2 ≤ i → (f i : ℝ) = a * x i + b * y i + c * z i) :
    Tendsto (fun i => (f i : ℝ) / x i) atTop (𝓝 a) := by
  have t := ((tendsto_const_nhds (x := a)).add (s.left.const_mul b)).add
    (s.right.const_mul c)
  rw [mul_zero, mul_zero, add_zero, add_zero] at t
  apply t.congr'
  filter_upwards [s.pos, eventually_ge_atTop 2] with i hi hi'
  rw [h i hi', add_div, add_div, mul_div_cancel_right₀ a hi.ne', mul_div_assoc,
    mul_div_assoc]

private theorem Scale.factor {x y z : ℕ → ℝ} (s : Scale x y z)
    {f g : ℕ → ℕ} {a d : ℝ} (b c e l : ℝ) (hd : d ≠ 0)
    (hf : ∀ i, 2 ≤ i → (f i : ℝ) = a * x i + b * y i + c * z i)
    (hg : ∀ i, 2 ≤ i → (g i : ℝ) = d * x i + e * y i + l * z i) :
    CostFactor f g (a / d) := by
  apply ((s.limit hf).div (s.limit hg) hd).congr'
  filter_upwards [s.pos] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

private theorem invLimit : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem powers (d : ℕ) : Scale (fun n => (n : ℝ) ^ d * n ^ 2)
    (fun n => (n : ℝ) ^ d * n) (fun n => (n : ℝ) ^ d) := by
  have h := invLimit.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine ⟨?_, invLimit.congr' ?_, h.congr' ?_⟩
  all_goals
    filter_upwards [eventually_ge_atTop 1] with i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
  · positivity
  · field_simp
  · field_simp

private theorem roundsLimit : Tendsto (fun k => (ksRounds k : ℝ)) atTop atTop := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ (2 * b))] with k hk
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have := log_le_ksRounds k
  omega

private theorem width : Scale (fun k => (ksRounds k : ℝ)) (fun _ => 1) (fun _ => 1) :=
  ⟨roundsLimit.eventually (eventually_gt_atTop 0), tendsto_const_nhds.div_atTop roundsLimit,
    tendsto_const_nhds.div_atTop roundsLimit⟩

private theorem affine {f g : ℕ → ℕ} {a d : ℝ} (b e : ℝ) (hd : d ≠ 0)
    (hf : ∀ k, 2 ≤ k → (f k : ℝ) = a * ksRounds k + b)
    (hg : ∀ k, 2 ≤ k → (g k : ℝ) = d * ksRounds k + e) :
    CostFactor f g (a / d) := by
  apply width.factor b 0 e 0 hd
  · exact fun k hk => by simpa using hf k hk
  · exact fun k hk => by simpa using hg k hk

private theorem pairs_cast (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - n) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Rec.pairs n)
  push_cast at h
  linarith

private theorem sub7 (n : ℕ) : 2 * n ≤ 7 * n ^ 2 := by
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem sub9 (n : ℕ) : 3 * n ≤ 9 * n ^ 2 := by
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem rounds_ge (k : ℕ) : (1 : ℝ) ≤ ksRounds k := by
  exact_mod_cast one_le_ksRounds k

/-- Limiting gate and tape factors of addition at fixed width. -/
theorem addQ_factors_shares (k q : ℕ) (hk : 2 ≤ k) :
    CostFactor (fun n => (addQ n k q).size) (fun n => (compactAdd n k).size)
      ((14 * (ksRounds k : ℝ) + 3) / (7 * ksRounds k)) ∧
    CostFactor (fun n => (addQ n k q).randCount) (fun n => (compactAdd n k).randCount)
      ((6 * (ksRounds k : ℝ) + 1) / (3 * ksRounds k)) := by
  let r : ℝ := ksRounds k
  have := rounds_ge k
  constructor
  · apply (powers 0).factor (6 - 4 * r) 2 (2 - 2 * r) 0 (by linarith)
    · intro n hn
      rw [(addQ_cost n k q hn hk).1]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 n)]
      unfold r
      ring
    · intro n hn
      rw [(compactAdd_cost n k hn hk).1]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 n)]
      unfold r
      ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : (0 : ℝ) < ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      rw [pairs_cast]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [(addQ_cost n k q hn hk).2, (compactAdd_cost n k hn hk).2]
    push_cast
    rw [mul_div_mul_right _ _ hp.ne']

private theorem twice {f g : ℕ → ℕ} (d b e : ℝ) (hd : 0 < d)
    (hf : ∀ k, 2 ≤ k → (f k : ℝ) = 2 * d * ksRounds k + b)
    (hg : ∀ k, 2 ≤ k → (g k : ℝ) = d * ksRounds k + e) :
    CostFactor f g 2 := by
  simpa only [mul_div_cancel_right₀ _ hd.ne'] using affine b e hd.ne' hf hg

/-- Each of the two addition costs has limiting factor two at fixed share count. -/
theorem addQ_factors_width (n q : ℕ) (hn : 2 ≤ n) :
    CostFactor (fun k => (addQ n k q).size) (fun k => (compactAdd n k).size) 2 ∧
    CostFactor (fun k => (addQ n k q).randCount) (fun k => (compactAdd n k).randCount) 2 := by
  let m : ℝ := n
  let p : ℝ := (n * (n - 1) / 2 : ℕ)
  have hm : 2 ≤ m := by unfold m; exact_mod_cast hn
  have hp : 0 < p := by unfold p; rw [pairs_cast]; unfold m at hm; nlinarith
  constructor
  · apply twice (7 * m ^ 2 - 2 * m) (3 * m ^ 2 + 6 * m + 2) (2 * m) (by nlinarith)
    · intro k hk
      rw [(addQ_cost n k q hn hk).1]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 n)]
      unfold m
      ring
    · intro k hk
      rw [(compactAdd_cost n k hn hk).1]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 n)]
      unfold m
      ring
  · apply twice (3 * p) p 0 (by positivity)
    · intro k hk
      rw [(addQ_cost n k q hn hk).2]
      push_cast
      unfold p
      ring
    · intro k hk
      rw [(compactAdd_cost n k hn hk).2]
      push_cast
      unfold p
      ring

/-- The fold has separate leading coefficients for the two costs. -/
theorem a2bQ_factors_shares (k q : ℕ) :
    CostFactor (fun n => (a2bQ n k q).size) (fun n => (ksCgvA2B n k).size)
      ((14 * (ksRounds k : ℝ) + 2) / (9 * ksRounds k - 3)) ∧
    CostFactor (fun n => (a2bQ n k q).randCount) (fun n => (ksCgvA2B n k).randCount)
      ((6 * (ksRounds k : ℝ)) / (3 * ksRounds k - 1)) := by
  let r : ℝ := ksRounds k
  have hr := rounds_ge k
  have hr' := one_le_ksRounds k
  constructor
  · apply (powers 1).factor (7 - 18 * r) (4 * r - 8) (9 - 12 * r) (3 * r - 5)
      (by linarith)
    · intro n hn
      rw [a2bQ_size_eq]
      push_cast [Nat.cast_sub hr', Nat.cast_sub (sub7 n), Nat.cast_sub (show 1 ≤ n by omega)]
      unfold r
      ring
    · intro n hn
      rw [ksCgvA2B_size_eq]
      push_cast [Nat.cast_sub hr', Nat.cast_sub (sub9 n), Nat.cast_sub (show 1 ≤ n by omega)]
      unfold r
      ring
  · rw [show 6 * (ksRounds k : ℝ) / (3 * ksRounds k - 1) =
        3 * r / ((3 * r - 1) / 2) by unfold r; rw [div_div_eq_mul_div]; ring]
    apply (powers 1).factor (1 - 6 * r) (3 * r - 1) (2 - 3 * r) ((3 * r - 3) / 2)
      (by unfold r; linarith)
    · intro n hn
      rw [a2bQ_randCount_eq]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), pairs_cast]
      unfold r
      ring
    · intro n hn
      rw [ksCgvA2B_randCount_eq]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), pairs_cast,
        Nat.cast_sub (show 1 ≤ 3 * ksRounds k by omega)]
      unfold r
      ring

/-- In the width limit the gate ratio retains a dependence on the share count. -/
theorem a2bQ_factors_width (n q : ℕ) (hn : 2 ≤ n) :
    CostFactor (fun k => (a2bQ n k q).size) (fun k => (ksCgvA2B n k).size)
      ((14 * (n : ℝ) ^ 2 - 4 * n) / (9 * (n : ℝ) ^ 2 - 3 * n)) ∧
    CostFactor (fun k => (a2bQ n k q).randCount) (fun k => (ksCgvA2B n k).randCount) 2 := by
  let m : ℝ := n
  let d : ℝ := (n - 1 : ℕ)
  let p : ℝ := (n * (n - 1) / 2 : ℕ)
  have hm : 2 ≤ m := by unfold m; exact_mod_cast hn
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < n - 1 by omega)
  have hp : 0 < p := by unfold p; rw [pairs_cast]; unfold m at hm; nlinarith
  constructor
  · rw [← mul_div_mul_left _ _ hd.ne']
    apply affine (d * (2 * m ^ 2 + 9 * m + 1) + 1) (d * (6 * m - 3 * m ^ 2 + 1) + 1)
      (mul_ne_zero hd.ne' (by unfold m at hm; nlinarith))
    · intro k _
      rw [a2bQ_size_eq]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 n)]
      unfold d m
      ring
    · intro k _
      rw [ksCgvA2B_size_eq]
      push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub9 n)]
      unfold d m
      ring
  · apply twice (d * 3 * p) (d * m) (d * (m - p)) (by positivity)
    · intro k _
      rw [a2bQ_randCount_eq]
      push_cast
      unfold d m p
      ring
    · intro k _
      have := one_le_ksRounds k
      rw [ksCgvA2B_randCount_eq]
      push_cast [Nat.cast_sub (show 1 ≤ 3 * ksRounds k by omega)]
      unfold d m p
      ring

/-- The sum of squared block sizes over the internal nodes. -/
def blockSquares (n : ℕ) : ℝ := byLevel (fun i => i ^ 2) n

/-- The sum of block sizes over the internal nodes. -/
def blockLengths (n : ℕ) : ℝ := byLevel id n

private def nodes (n : ℕ) : ℝ := (n - 1 : ℕ)

private theorem split (n : ℕ) (hn : 2 ≤ n) :
    blockSquares n = blockSquares (n / 2) + blockSquares (n - n / 2) + (n : ℝ) ^ 2 ∧
    blockLengths n = blockLengths (n / 2) + blockLengths (n - n / 2) + n ∧
    nodes n = nodes (n / 2) + nodes (n - n / 2) + 1 := by
  unfold blockSquares blockLengths nodes
  simp only [← treeSum_byLevel, Rec.treeSum_split _ hn, id_eq, Nat.cast_add, Nat.cast_pow,
    true_and]
  exact_mod_cast (show n - 1 = n / 2 - 1 + (n - n / 2 - 1) + 1 by omega)

private theorem tree_poly (f : ℕ → ℕ) (a b c : ℝ)
    (h : ∀ i, (f i : ℝ) = a * (i : ℝ) ^ 2 + b * i + c) (n : ℕ) :
    (Rec.treeSum f n : ℝ) = a * blockSquares n + b * blockLengths n + c * nodes n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨x, y, z⟩ := split n hn
      rw [Rec.treeSum_split _ hn, Nat.cast_add, Nat.cast_add, h, ih (n / 2) (by omega),
        ih (n - n / 2) (by omega), x, y, z]
      ring
    · simp [blockSquares, blockLengths, nodes, ← treeSum_byLevel,
        Rec.treeSum_leaf _ (show n < 2 by omega), show n - 1 = 0 by omega]

private theorem sq_bound (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ blockSquares n := by
  rw [(split n hn).1]
  unfold blockSquares
  exact le_add_of_nonneg_left (by positivity)

private theorem sq_pos (n : ℕ) (hn : 2 ≤ n) : 0 < blockSquares n :=
  lt_of_lt_of_le (by positivity) (sq_bound n hn)

private theorem lengths_bound (u : ℝ) (n : ℕ) :
    2 * u * blockLengths n ≤ u ^ 2 * blockSquares n + nodes n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨x, y, z⟩ := split n hn
      rw [x, y, z]
      linarith only [ih (n / 2) (by omega), ih (n - n / 2) (by omega),
        sq_nonneg (u * n - 1)]
    · simp [blockSquares, blockLengths, nodes, ← treeSum_byLevel,
        Rec.treeSum_leaf _ (show n < 2 by omega), show n - 1 = 0 by omega]

private theorem nodes_limit :
    Tendsto (fun n => nodes n / blockSquares n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invLimit
  · exact Eventually.of_forall fun n => by unfold nodes blockSquares; positivity
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz : nodes n ≤ (n : ℝ) := by unfold nodes; exact_mod_cast Nat.sub_le n 1
  rw [div_le_div_iff₀ (sq_pos n hn) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans
    (by rw [← pow_two]; exact sq_bound n hn)

/-- For every sequence of share counts tending to infinity, linear charges
are negligible relative to quadratic charges on the same tree. -/
theorem blockLengths_limit :
    Tendsto (fun n => blockLengths n / blockSquares n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (by unfold blockLengths blockSquares; positivity), ?_⟩
  intro u hu
  filter_upwards [eventually_ge_atTop 2, nodes_limit.eventually
    (gt_mem_nhds (show 0 < u ^ 2 by positivity))] with n hn h
  have h' := (div_lt_iff₀ (sq_pos n hn)).mp h
  rw [div_lt_iff₀ (sq_pos n hn), ← mul_lt_mul_iff_right₀ hu]
  linarith only [lengths_bound u n, h']

private theorem tree_scale : Scale blockSquares blockLengths nodes :=
  ⟨(eventually_ge_atTop 2).mono sq_pos, blockLengths_limit, nodes_limit⟩

private theorem tree_counts (n k q : ℕ) :
    ((recA2BQ n k q).size : ℝ) = (14 * ksRounds k + 4 : ℝ) * blockSquares n +
      (5 - 4 * ksRounds k) * blockLengths n + 2 * nodes n ∧
    ((recA2B n k).size : ℝ) = (9 * ksRounds k - 1 : ℝ) * blockSquares n +
      (2 - 3 * ksRounds k) * blockLengths n + 2 * nodes n := by
  rw [(recA2BQ_cost n k q).1, recA2BQGates, recA2B_size, recA2BGates]
  constructor
  · apply tree_poly
    intro i
    rw [treeGates_eq]
    push_cast [Nat.cast_sub (one_le_ksRounds k), Nat.cast_sub (sub7 i)]
    ring
  · apply tree_poly
    intro i
    have h := congrArg (Nat.cast : ℕ → ℝ) (Rec.gates_eq k i)
    push_cast [Nat.cast_sub (one_le_ksRounds k)] at h
    linarith

private theorem tree_ratio (n k q : ℕ) (hn : 2 ≤ n) :
    ((recA2BQ n k q).randCount : ℝ) / (recA2B n k).randCount = 2 := by
  have h := Rec.wordBounds.lower n k hn
  have := one_le_ksRounds k
  have hp : 0 < ksRounds k * n ^ 2 := by positivity
  have hw : (0 : ℝ) < (recA2B n k).randCount := by
    exact_mod_cast (show 0 < (recA2B n k).randCount by omega)
  rw [recA2BQ_randCount_double, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hw.ne']

/-- Limiting gate and tape factors of the balanced tree at fixed width. -/
theorem recA2BQ_factors_shares (k q : ℕ) :
    CostFactor (fun n => (recA2BQ n k q).size) (fun n => (recA2B n k).size)
      ((14 * (ksRounds k : ℝ) + 4) / (9 * ksRounds k - 1)) ∧
    CostFactor (fun n => (recA2BQ n k q).randCount) (fun n => (recA2B n k).randCount) 2 := by
  have := rounds_ge k
  refine ⟨tree_scale.factor (5 - 4 * ksRounds k) 2 (2 - 3 * ksRounds k) 2 (by linarith)
    (fun n _ => (tree_counts n k q).1) (fun n _ => (tree_counts n k q).2), ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (tree_ratio n k q hn).symm

/-- Limiting gate and tape factors of the balanced tree at fixed share count. -/
theorem recA2BQ_factors_width (n q : ℕ) (hn : 2 ≤ n) :
    CostFactor (fun k => (recA2BQ n k q).size) (fun k => (recA2B n k).size)
      ((14 * blockSquares n - 4 * blockLengths n) /
        (9 * blockSquares n - 3 * blockLengths n)) ∧
    CostFactor (fun k => (recA2BQ n k q).randCount) (fun k => (recA2B n k).randCount) 2 := by
  have hd : 9 * blockSquares n - 3 * blockLengths n ≠ 0 := by
    have hm : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hz : nodes n ≤ (n : ℝ) := by unfold nodes; exact_mod_cast Nat.sub_le n 1
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith [lengths_bound 1 n, sq_bound n hn]
  constructor
  · apply affine (4 * blockSquares n + 5 * blockLengths n + 2 * nodes n)
      (2 * blockLengths n - blockSquares n + 2 * nodes n) hd
    · intro k _
      rw [(tree_counts n k q).1]
      ring
    · intro k _
      rw [(tree_counts n k q).2]
      ring
  · apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun k => (tree_ratio n k q hn).symm

/-- For width at most one, the reference addition uses one gate per share.
The ratio of gate counts diverges with the share count. -/
theorem addQ_ratio_small_width (k q : ℕ) (hk : k ≤ 1) :
    Tendsto (fun n => ((addQ n k q).size : ℝ) / (compactAdd n k).size) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(addQ_difference n k q).1, (compactAdd_cost_small n k (.inl hk)).1,
    le_div_iff₀ (by positivity), ← Nat.cast_mul]
  exact_mod_cast (show n * n ≤ n + (10 * n ^ 2 + 2 * n + 2 +
    (ksRounds k - 1) * (7 * n ^ 2 - 2 * n)) by rw [← pow_two]; omega)

/-- At a single share the reference adder uses one gate at every width.
The ratio of gate counts diverges with the width. -/
theorem addQ_ratio_one_share (q : ℕ) :
    Tendsto (fun k => ((addQ 1 k q).size : ℝ) / (compactAdd 1 k).size) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ roundsLimit
  filter_upwards with k
  rw [(addQ_difference 1 k q).1, (compactAdd_cost_small 1 k (.inr le_rfl)).1,
    Nat.cast_one, div_one]
  norm_cast
  omega

end Masking.PINIModQ
