/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Price

/-!
# Limit ratios of the two A2B minima

The balanced tree contains asymptotically twice as many pairs as its
root. Its total internal node size has lower order. Both estimates
hold along all positive share counts, including odd counts.
-/

@[expose] public section

namespace Masking.PINIConv.Price

open Direct Filter
open scoped Topology

private theorem levels (e n : ℕ) (hn : n ≤ 2 ^ e) :
    leftCount n ≤ mass n ∧ mass n ≤ n * e := by
  rw [← tree_left, ← tree_mass]
  induction e generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]
  | succ e ih =>
    by_cases h : 2 ≤ n
    · rw [pow_succ] at hn
      have := ih (n / 2) (by omega)
      have := ih (n - n / 2) (by omega)
      rw [Rec.treeSum_split _ h, Rec.treeSum_split _ h, Nat.mul_succ]
      have t : n / 2 * e + (n - n / 2) * e = n * e := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      simp only [id_eq]
      omega
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

private theorem log_top : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

private theorem small_log :
    Tendsto (fun n : ℕ => ((Nat.log 2 n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have e := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (r := 2)
    one_lt_two).tendsto_div_nhds_zero.comp log_top
  simp only [Function.comp_def, pow_one] at e
  have h : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (.of_forall fun i => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  simpa only [add_div, add_zero] using h.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

private def Scaled (f : ℕ → ℕ) (x : ℝ) :=
  Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 x)

variable {f g u : ℕ → ℕ} {x y : ℝ}

private theorem small (h : ∀ n, f n ≤ n * (Nat.log 2 n + 1)) : Scaled f 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small_log
    (.of_forall fun i => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (f n : ℝ) ≤ n * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast h n
  refine (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (n : ℝ) ^ 2)).trans_eq ?_
  rw [sq, mul_div_mul_left _ _ (by positivity : (n : ℝ) ≠ 0)]

private theorem Scaled.add (a : Scaled f x) (b : Scaled g y) :
    Scaled (fun n => f n + g n) (x + y) := by
  unfold Scaled at *
  simpa only [Nat.cast_add, add_div] using a.add b

private theorem Scaled.scale (a : Scaled f x) (k : ℕ) :
    Scaled (fun n => k * f n) (k * x) := by
  unfold Scaled at *
  simpa only [Nat.cast_mul, mul_div_assoc] using a.const_mul (k : ℝ)

private theorem Scaled.remove (a : Scaled f x) (b : Scaled g 0)
    (e : ∀ n, u n + g n = f n) : Scaled u x := by
  unfold Scaled at *
  have t := a.sub b
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with n
  simp only [← e n, Nat.cast_add, add_div, add_sub_cancel_right]

private theorem ordered : Scaled (fun n => n * (n - 1)) 1 := by
  have h : Scaled (fun n => n ^ 2) 1 := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Nat.cast_pow, div_self (by positivity : (n : ℝ) ^ 2 ≠ 0)]
  apply h.remove (g := id) (small fun n => Nat.le_mul_of_pos_right _ (by omega))
  intro n
  have h := ISW.pairs_count n
  rw [CGV.pairs_length] at h
  have := Rec.pairs n
  simp only [id_eq]
  omega

private theorem root : Scaled (fun n => n * (n - 1) / 2) (1 / 2) := by
  have h := ordered
  unfold Scaled at h
  apply (h.div_const 2).congr'
  filter_upwards with n
  have e := ISW.pairs_count n
  rw [CGV.pairs_length] at e
  have a : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast e.symm
  rw [a]
  ring

private theorem level_bounds (n : ℕ) :
    leftCount n ≤ mass n ∧ mass n ≤ n * (Nat.log 2 n + 1) :=
  levels _ n (Nat.lt_pow_succ_log_self (by decide) n).le

private theorem left : Scaled leftCount 0 :=
  small fun n => (level_bounds n).1.trans (level_bounds n).2

/-- The binary digit correction is negligible compared with the square of the share count. -/
theorem pair_limit : Tendsto (fun n : ℕ => (pairCount n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  apply ordered.remove left
  intro n
  rw [← tree_pairs, pair_partition]

private theorem sparse_gates (k : ℕ) :
    Scaled (fun n => (sparseRecA2B n k).size) (14 * ksRounds k) := by
  have m : Scaled mass 0 := small fun n => (level_bounds n).2
  have d : Scaled (fun n => n - 1) 0 :=
    small fun n => (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have f : Scaled pairCount 1 := pair_limit
  have t := ((f.scale (14 * ksRounds k)).add (m.scale (5 * ksRounds k + 2))).add d
  simp only [mul_one, mul_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at t
  exact t.remove left (fun n => (sparseRecA2B_savings n k).1.trans (piniRecA2B_size_eq n k))

private theorem sparse_words (k : ℕ) :
    Scaled (fun n => (sparseRecA2B n k).randCount) (3 * ksRounds k) := by
  have f : Scaled pairCount 1 := pair_limit
  have t := f.scale (3 * ksRounds k)
  simp only [mul_one, Nat.cast_mul, Nat.cast_ofNat] at t
  simpa only [(sparseRecA2B_savings _ _).2, piniRecA2B_randCount_eq] using t

/-- The ratio of the least SNI and PINI gate counts in the A2B families. -/
noncomputable def gateRatio (n k : ℕ) : ℝ :=
  (min (cgvA2B n k).size (strongSparseA2B n k).size : ℕ) /
    (min (cgvA2B n k).size (sparseRecA2B n k).size : ℕ)

/-- The corresponding ratio for random words. -/
noncomputable def wordRatio (n k : ℕ) : ℝ :=
  (min (cgvA2B n k).randCount (strongSparseA2B n k).randCount : ℕ) /
    (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount : ℕ)

private theorem ratios (n k : ℕ) (h : 6 ≤ n ∨ 12 ≤ k) :
    gateRatio n k = ((strongSparseA2B n k).size : ℝ) / (sparseRecA2B n k).size ∧
    wordRatio n k = ((strongSparseA2B n k).randCount : ℝ) / (sparseRecA2B n k).randCount := by
  have := (recA2B_size_lt_cgvA2B_iff n k).mpr (by omega)
  have := xorRecA2B_savings n k
  have := strongSparseA2B_savings n k
  have := strongSparseA2B_cost n k
  have hw : (recA2B n k).randCount ≤ (cgvA2B n k).randCount := by
    by_cases hn : 2 ≤ n
    · exact ((recA2B_randCount_lt_cgvA2B_iff n k).mpr (by omega)).le
    rw [recA2B_randCount, recA2BRand, Rec.treeSum_leaf _ (by omega)]
    exact Nat.zero_le _
  unfold gateRatio wordRatio
  constructor <;> rw [min_eq_right (by omega), min_eq_right (by omega)]

private theorem ratio {a b c : ℕ → ℕ} {r s : ℝ} (ha : Scaled a r) (hb : Scaled b s)
    (e : ∀ n, c n = a n + b n) (hr : r ≠ 0) :
    Tendsto (fun n => (c n : ℝ) / a n) atTop (𝓝 ((r + s) / r)) := by
  have q := ha.add hb
  unfold Scaled at ha q
  apply (q.div ha hr).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [e, Pi.div_apply, div_div_div_cancel_right₀ (by positivity : (n : ℝ) ^ 2 ≠ 0)]

/-- Price of SNI at fixed width as the share count grows, for the two A2B minima. -/
theorem share_limits (k : ℕ) :
    Tendsto (fun n => gateRatio n k) atTop (𝓝 ((14 * (ksRounds k : ℝ) + 1) / (14 * ksRounds k))) ∧
    Tendsto (fun n => wordRatio n k) atTop (𝓝 ((3 * (ksRounds k : ℝ) + 1 / 2) / (3 * ksRounds k))) := by
  have hp : 0 < ksRounds k := one_le_ksRounds k
  constructor
  · apply (ratio (sparse_gates k) ordered (c := fun n => (strongSparseA2B n k).size)
      (fun n => (strongSparseA2B_cost n k).1) (by positivity)).congr'
    filter_upwards [eventually_ge_atTop 6] with n hn
    exact (ratios n k (.inl hn)).1.symm
  · apply (ratio (sparse_words k) root (c := fun n => (strongSparseA2B n k).randCount)
      (fun n => (strongSparseA2B_cost n k).2) (by positivity)).congr'
    filter_upwards [eventually_ge_atTop 6] with n hn
    exact (ratios n k (.inl hn)).2.symm

private theorem width {a c : ℕ → ℕ} (d b : ℕ) (e : ∀ k, c k = a k + d)
    (h : ∀ k, ksRounds k ≤ a k + b) :
    Tendsto (fun k => (c k : ℝ) / a k) atTop (𝓝 1) := by
  have t : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [log_top.eventually (eventually_ge_atTop (2 * (m + b)))] with k hk
    have e : 2 * (m + b) ≤ Nat.log 2 k := hk
    have := log_le_ksRounds k
    have := h k
    omega
  have q := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (d : ℝ)).comp t
  have z := q.const_add 1
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with k hk
  have : 0 < a k := hk
  rw [Function.comp_apply, e, Nat.cast_add, add_div, div_self (by positivity : (a k : ℝ) ≠ 0)]

/-- At any fixed share count of at least two, both ratios tend to one with the width. -/
theorem width_limits (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (gateRatio n) atTop (𝓝 1) ∧ Tendsto (wordRatio n) atTop (𝓝 1) := by
  have r (k) : ksRounds k ≤ (piniRecA2B n k).randCount := by
    rw [piniRecA2B_randCount_eq]
    exact le_trans (by omega : ksRounds k ≤ 3 * ksRounds k)
      (Nat.le_mul_of_pos_right _ ((pair_pos n).mpr hn))
  constructor
  · have h (k) : ksRounds k ≤ (sparseRecA2B n k).size + leftCount n := by
      rw [(sparseRecA2B_savings n k).1, piniRecA2B_size_eq]
      have := Nat.le_mul_of_pos_right (14 * ksRounds k) ((pair_pos n).mpr hn)
      omega
    apply (width (n * (n - 1)) _ (c := fun k => (strongSparseA2B n k).size)
      (fun k => (strongSparseA2B_cost n k).1) h).congr'
    filter_upwards [eventually_ge_atTop 12] with k hk
    exact (ratios n k (.inr hk)).1.symm
  · have h (k) : ksRounds k ≤ (sparseRecA2B n k).randCount + 0 := by
      rw [(sparseRecA2B_savings n k).2]
      exact r k
    apply (width (n * (n - 1) / 2) _ (c := fun k => (strongSparseA2B n k).randCount)
      (fun k => (strongSparseA2B_cost n k).2) h).congr'
    filter_upwards [eventually_ge_atTop 12] with k hk
    exact (ratios n k (.inr hk)).2.symm

/-- Both B2A minima are positive at nontrivial share counts, so each common
minimum divided by itself is one at every width. -/
theorem b2a_positive (n k : ℕ) (hn : 2 ≤ n) :
    0 < min (min (bczGates n) (coronGates n) + 1) (piniRecB2A n k).size ∧
    0 < min (bczRand n) (piniRecB2A n k).randCount := by
  have hw : 0 < bczRand n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bczRand]
    omega
  rw [piniRecB2A_size_eq n k hn, piniRecB2A_randCount_eq n k hn]
  omega

end Masking.PINIConv.Price
