/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.RegisterCounts
public import Masking.Explore.PINIConv.PriceLimits
public import Masking.Explore.PINIModQ.Factors
import Mathlib.Tactic.Linarith

/-!
# Limit ratios for registered cells and their composition

Use the square of the share count and the number of rounds as the two
scales. Adding costs before taking a ratio accounts for the different
weights of the two conversions.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed Pipeline PINIConv Direct PINIModQ Filter Topology

private def Quad (f : ℕ → ℕ) (a : ℝ) :=
  Tendsto (fun n => (f n : ℝ) / (n : ℝ)^2) atTop (𝓝 a)

private theorem height_bound (n : ℕ) : n * Nat.clog 2 n ≤ 2 * mass n := by
  rw [← tree_mass]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have bound (i : ℕ) (hi : i < n) (hn : n ≤ i*4) :
          i * Nat.clog 2 n ≤ 2 * Rec.treeSum id i + i * 2 := by
        have t : Nat.clog 2 n ≤ Nat.clog 2 i + 2 :=
          Nat.clog_le_of_le_pow (by
            rw [pow_add]
            exact hn.trans (Nat.mul_le_mul_right 4 (Nat.le_pow_clog (by decide) i)))
        exact (Nat.mul_le_mul_left i t).trans (by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (ih i hi) _)
      have a := bound (n/2) (by omega) (by omega)
      have b := bound (n-n/2) (by omega) (by omega)
      have e := Nat.add_le_add a b
      rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)] at e
      rw [Rec.treeSum_split _ h,id_eq]
      omega
    rw [Nat.clog_of_right_le_one (by omega),mul_zero]
    omega

private theorem small {f : ℕ → ℕ} (h : ∀ n, 2 ≤ n → f n ≤ 8 * (n^2 - pairCount n)) :
    Quad f 0 := by
  have t := ((tendsto_const_nhds (x := (1 : ℝ))).sub Price.pair_limit).const_mul 8
  rw [sub_self,mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (.of_forall fun i => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have z : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : (f n : ℝ) + 8 * pairCount n ≤ 8 * (n : ℝ)^2 := by
    exact_mod_cast (show f n + 8 * pairCount n ≤ 8 * n^2 by
      have := Direct.squares n; have := h n hn; omega)
  rw [div_le_iff₀ (by positivity)]
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

private theorem tiny {f : ℕ → ℕ} (h : ∀ n, 2 ≤ n → f n ≤ n) : Quad f 0 :=
  small fun n hn => by have := Direct.squares n; have := h n hn; omega

private theorem Quad.pred {f : ℕ → ℕ} {x : ℝ} (h : Quad f x) : Quad (fun n => f (n-1)) x := by
  have t : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn using by omega
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have a := (h.comp t).mul (u.pow 2)
  rw [sub_zero, one_pow, mul_one] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have z : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  field_simp

private theorem root_limit : Quad Product.pairs (1/2) := by
  have e := (tendsto_const_nhds (x := (1 : ℝ))).sub (tiny (f := id) (by simp))
  rw [sub_zero] at e
  apply (e.div_const 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := congrArg (Nat.cast : ℕ → ℝ) (Rec.pairs n)
  push_cast at h
  simp only [id_eq, Product.pairs]
  field_simp
  linarith

private theorem fold_limit : Quad (fun n => foldWords (n-1)) (1/2) := by
  have q := tiny (f := fun n => min (Product.pairs n) 3) (fun n hn => by
    by_cases h : n = 2
    · subst n; decide
    omega)
  have a := root_limit.sub q
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [← sub_div,← Nat.cast_sub (min_le_left _ _),foldWords,Nat.sub_add_cancel (by omega)]
  unfold Product.pairs
  congr 2
  omega

private theorem rounds_top : Tendsto (fun k => (ksRounds k : ℝ)) atTop atTop := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).comp
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (2^(2*i))] with k hk
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have := log_le_ksRounds k
  omega

private structure Trend (f : ℕ → ℕ → ℕ) (a b : ℕ → ℝ) : Prop where
  shares (k : ℕ) : Quad (fun n => f n k) (a k)
  width (n : ℕ) (hn : 2 ≤ n) : CostFactor (f n) ksRounds (b n)

variable {f g v : ℕ → ℕ → ℕ} {a b c d : ℕ → ℝ}

private theorem Quad.weight {u : ℕ → ℕ} {x : ℝ} (h : Quad u x) (r s : ℕ) :
    Trend (fun n k => (r*ksRounds k+s)*u n)
      (fun k => (r*(ksRounds k : ℝ)+s)*x) (fun n => r*(u n : ℝ)) := by
  constructor
  · intro k
    unfold Quad at *
    simpa only [Nat.cast_mul,Nat.cast_add,mul_div_assoc] using
      h.const_mul (r*(ksRounds k : ℝ)+s)
  · intro n _
    have t := (tendsto_const_nhds (x := (r:ℝ)*u n)).add
      ((tendsto_const_nhds (x := (s:ℝ)*u n)).div_atTop rounds_top)
    rw [add_zero] at t
    apply t.congr'
    filter_upwards with k
    have hpos := one_le_ksRounds k
    push_cast
    field_simp

private theorem Quad.flat {u : ℕ → ℕ} {x : ℝ} (h : Quad u x) :
    Trend (fun n _ => u n) (fun _ => x) (fun _ => 0) :=
  ⟨fun _ => h,fun _ _ => tendsto_const_nhds.div_atTop rounds_top⟩

private theorem Trend.add (h : Trend f a b) (i : Trend g c d) :
    Trend (fun n k => f n k + g n k) (fun k => a k + c k) (fun n => b n + d n) := by
  constructor
  · intro k
    have x := h.shares k
    have y := i.shares k
    unfold Quad at *
    simpa only [Nat.cast_add,add_div] using x.add y
  · intro n hn
    have x := h.width n hn
    have y := i.width n hn
    unfold CostFactor at *
    simpa only [Nat.cast_add,add_div] using x.add y

private theorem Trend.replace (h : Trend f a b) (e : ∀ n k, 2 ≤ n → v n k = f n k) :
    Trend v a b := by
  constructor
  · intro k
    apply (h.shares k).congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [e n k hn]
  · intro n hn
    simpa only [show v n = f n from funext fun k => e n k hn] using h.width n hn

private theorem Trend.remove (h : Trend f a b) (i : Trend g (fun _ => 0) (fun _ => 0))
    (e : ∀ n k, v n k + g n k = f n k) : Trend v a b := by
  constructor
  · intro k
    have t := (h.shares k).sub (i.shares k)
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [← e,Nat.cast_add,add_div,add_sub_cancel_right]
  · intro n hn
    have t := (h.width n hn).sub (i.width n hn)
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with k
    rw [← e,Nat.cast_add,add_div,add_sub_cancel_right]

private theorem Trend.pred (h : Trend f a b) (e : ∀ k, f 1 k = 0) (z : b 1 = 0) :
    Trend (fun n k => f (n-1) k) a (fun n => b (n-1)) := by
  refine ⟨fun k => (h.shares k).pred,?_⟩
  intro n hn
  by_cases u : n = 2
  · subst n
    simp only [show 2-1 = 1 by decide,z,CostFactor,e,Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  exact h.width _ (by omega)

/-- The ratio of the two costs in both limits. The first function fixes
the width. The second fixes a share count of at least two. -/
def Factors (f g : ℕ → ℕ → ℕ) (a b : ℕ → ℝ) (lo : ℕ := 0) : Prop :=
  (∀ k, lo ≤ k → CostFactor (fun n => f n k) (fun n => g n k) (a k)) ∧
  (∀ n, 2 ≤ n → CostFactor (f n) (g n) (b n))

private theorem Trend.ratio (h : Trend f a b) (i : Trend g c d)
    (x : ∀ k, c k ≠ 0) (y : ∀ n, 2 ≤ n → d n ≠ 0) :
    Factors f g (fun k => a k / c k) (fun n => b n / d n) := by
  constructor
  · intro k _
    apply ((h.shares k).div (i.shares k) (x k)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (n : ℝ)^2 ≠ 0) _ _
  · intro n hn
    apply ((h.width n hn).div (i.width n hn) (y n hn)).congr'
    filter_upwards with k
    have := one_le_ksRounds k
    exact div_div_div_cancel_right₀ (by positivity : (ksRounds k : ℝ) ≠ 0) _ _

private theorem line : Quad id 0 := tiny (by simp)
private theorem pred_line : Quad (fun n => n-1) 0 := tiny (by intros; omega)
private theorem pairs_tree : Quad pairCount 1 := Price.pair_limit
private theorem lengths_tree : Quad mass 0 :=
  small fun n _ => by have := Direct.squares n; omega
private theorem wait_tree : Quad maskWait 0 := by
  apply small
  intro n _
  unfold maskWait
  rw [Nat.mul_add,mul_one]
  have := Nat.mul_le_mul_right (Nat.clog 2 n) (Nat.sub_le n 1)
  have := height_bound n
  have := Direct.squares n
  omega

private theorem direct_g :
    Trend (fun n k => (robustKsAdd n k).size) (fun k => 18 * ksRounds k)
      (fun n => 36 * (Product.pairs n : ℝ) + 17 * n) := by
  have h := ((root_limit.weight 36 0).add (line.weight 17 4)).replace
    (v := fun n k => (robustKsAdd n k).size) (fun n k _ => (registered_accounts n k).1)
  norm_num at h
  convert h using 1
  funext k
  ring

private theorem direct_w :
    Trend (fun n k => (robustKsAdd n k).randCount) (fun k => ksRounds k)
      (fun n => 2 * (Product.pairs n : ℝ)) := by
  have h := (root_limit.weight 2 0).replace (v := fun n k => (robustKsAdd n k).randCount)
    (fun n k _ => (registered_accounts n k).2.1)
  norm_num at h
  convert h using 1
  funext k
  ring

/-- Gate coefficient of the registered return as the round count grows. -/
noncomputable def returnSlope (n : ℕ) : ℝ :=
  36 * (pairCount n : ℝ) + 17 * mass n + 2 * shortLeaves n

/-- Gate coefficient of each unregistered return. -/
noncomputable def plainSlope (n : ℕ) : ℝ :=
  14 * (pairCount n : ℝ) + 5 * mass n

/-- Gate coefficient of the registered mask conversion. -/
noncomputable def maskSlope (n : ℕ) : ℝ :=
  returnSlope n + (36 * (Product.pairs n : ℝ) + 17 * n) + 2 * maskWait n

/-- Gate coefficient of the unregistered mask conversion. -/
noncomputable def inputSlope (n : ℕ) : ℝ :=
  plainSlope (n-1) + (14 * (Product.pairs n : ℝ) + 5 * n)

private theorem return_g :
    Trend (fun n k => (robustRecA2B n k).size) (fun k => 36 * ksRounds k) returnSlope := by
  have l := tiny (f := shortLeaves) (fun _ _ => min_le_left _ _)
  have h := (((pairs_tree.weight 36 0).add (lengths_tree.weight 17 0)).add
    (l.weight 2 2)).replace (v := fun n k => (robustRecA2B n k).size)
      (fun n k _ => (registered_accounts n k).2.2.1)
  simpa using! h

private theorem return_w :
    Trend (fun n k => (robustRecA2B n k).randCount) (fun k => 2 * ksRounds k)
      (fun n => 2 * (pairCount n : ℝ)) := by
  simpa using (pairs_tree.weight 2 0).replace (v := fun n k => (robustRecA2B n k).randCount)
    (fun n k _ => (registered_accounts n k).2.2.2.1)

private theorem mask_g :
    Trend (fun n k => (robustRecB2A n k).size) (fun k => 54 * ksRounds k + 1) maskSlope := by
  have q : Quad (fun n => n^2) 1 := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_pow,div_self (by positivity)]
  have h := (((((return_g.add direct_g).add line.flat).add q.flat).add
    (pred_line.weight 0 4)).add (wait_tree.weight 2 2)).replace
      (v := fun n k => (robustRecB2A n k).size)
      (fun n k _ => by simpa using (registered_accounts n k).2.2.2.2.1)
  norm_num at h
  convert h using 1
  · funext k
    ring
  · rfl

private theorem mask_w :
    Trend (fun n k => (robustRecB2A n k).randCount) (fun k => 3 * ksRounds k + 1/2)
      (fun n => 2*(pairCount n : ℝ)+2*Product.pairs n) := by
  have h := (((return_w.add direct_w).add root_limit.flat).add pred_line.flat).replace
    (v := fun n k => (robustRecB2A n k).randCount)
    (fun n k _ => (registered_accounts n k).2.2.2.2.2)
  norm_num at h
  convert h using 1
  funext k
  ring

/-- The two marked tape lengths normalized by the square of the number of shares. -/
theorem marked_word_limits (k : ℕ) :
    Tendsto (fun n : ℕ => ((robustRecA2B n k).randCount : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (2 * ksRounds k)) ∧
    Tendsto (fun n : ℕ => ((robustRecB2A n k).randCount : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (3 * ksRounds k + 1/2)) :=
  ⟨return_w.shares k,mask_w.shares k⟩

private theorem plain_g :
    Trend (fun n k => (piniRecA2B n k).size) (fun k => 14 * ksRounds k) plainSlope := by
  simpa using! (((pairs_tree.weight 14 0).add (lengths_tree.weight 5 2)).add
    pred_line.flat).replace (v := fun n k => (piniRecA2B n k).size)
      (fun n k _ => piniRecA2B_size_eq n k)

private theorem plain_w :
    Trend (fun n k => (piniRecA2B n k).randCount) (fun k => 3 * ksRounds k)
      (fun n => 3 * (pairCount n : ℝ)) := by
  simpa using (pairs_tree.weight 3 0).replace (v := fun n k => (piniRecA2B n k).randCount)
    (fun n k _ => piniRecA2B_randCount_eq n k)

private theorem sparse_g :
    Trend (fun n k => (sparseRecA2B n k).size) (fun k => 14 * ksRounds k) plainSlope := by
  have h : Quad leftCount 0 := by
    apply small
    intro n _
    have := pair_partition n
    rw [tree_pairs] at this
    have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    rw [← sq] at this
    omega
  exact plain_g.remove h.flat fun n k => (sparseRecA2B_savings n k).1

private theorem sparse_w :
    Trend (fun n k => (sparseRecA2B n k).randCount) (fun k => 3 * ksRounds k)
      (fun n => 3 * (pairCount n : ℝ)) :=
  plain_w.replace fun n k _ => (sparseRecA2B_savings n k).2

private theorem input_g :
    Trend (fun n k => (piniRecB2A n k).size) (fun k => 21 * ksRounds k + 1) inputSlope := by
  have h := plain_g.pred (fun k => by rw [piniRecA2B_size_eq]; simp [pairCount,mass])
    (by simp [plainSlope,pairCount,mass])
  have one := tiny (f := fun _ => 1) (by intros; omega)
  have p := ((root_limit.weight 14 0).add (line.weight 5 2)).add one.flat
  have u := ((h.add p).add ((pred_line.weight 0 2).add (fold_limit.weight 0 2))).replace
    (v := fun n k => (piniRecB2A n k).size) (fun n k hn => by
      rw [piniRecB2A_size_eq n k hn,Direct.gates_eq]
      simp [Product.pairs,Nat.mul_add])
  norm_num at u
  convert u using 1
  · funext k
    ring
  · rfl

private theorem input_w :
    Trend (fun n k => (piniRecB2A n k).randCount) (fun k => 9/2 * ksRounds k + 1/2)
      (fun n => 3*(pairCount (n-1) : ℝ)+3*Product.pairs n) := by
  have h := plain_w.pred (fun k => by rw [piniRecA2B_randCount_eq]; simp [pairCount])
    (by simp [pairCount])
  have u := (((h.add (root_limit.weight 3 0)).add pred_line.flat).add fold_limit.flat).replace
    (v := fun n k => (piniRecB2A n k).randCount)
    (fun n k hn => piniRecB2A_randCount_eq n k hn)
  norm_num at u
  convert u using 1
  funext k
  ring

private theorem plain_pos (n : ℕ) (hn : 2 ≤ n) : 0 < plainSlope n := by
  unfold plainSlope
  have := (pair_pos n).2 hn
  positivity

private theorem root_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Product.pairs n := by
  have := Rec.pairs n
  unfold Product.pairs
  nlinarith

private theorem input_pos (n : ℕ) (hn : 2 ≤ n) : 0 < inputSlope n := by
  unfold inputSlope plainSlope
  positivity

/-- At fixed width the registered tree has the same gate factor against
the dense and sparse returns. The XOR refresh changes both factors. -/
theorem return_factors :
    let r := fun n k => (robustRecA2B n k).size
    let w := fun n k => (robustRecA2B n k).randCount
    let a := fun k => 36*(ksRounds k : ℝ) / (14*ksRounds k)
    let b := fun n => returnSlope n / plainSlope n
    let c := fun k => 2*(ksRounds k : ℝ) / (3*ksRounds k)
    let d := fun n => 2*(pairCount n : ℝ) / (3*pairCount n)
    Factors r (fun n k => (piniRecA2B n k).size) a b ∧
    Factors r (fun n k => (sparseRecA2B n k).size) a b ∧
    Factors r (fun n k => (xorRecA2B n k).size)
      (fun k => 36*(ksRounds k : ℝ)/(14*ksRounds k+2)) b ∧
    Factors w (fun n k => (piniRecA2B n k).randCount) c d ∧
    Factors w (fun n k => (sparseRecA2B n k).randCount) c d ∧
    Factors w (fun n k => (xorRecA2B n k).randCount)
      (fun k => 2*(ksRounds k : ℝ)/(3*ksRounds k+1)) d := by
  have x := (plain_g.add (pairs_tree.weight 0 2)).replace
    (v := fun n k => (xorRecA2B n k).size)
    (fun n k _ => by simpa using (piniRecA2B_savings n k).1.symm)
  have y := (plain_w.add pairs_tree.flat).replace
    (v := fun n k => (xorRecA2B n k).randCount)
    (fun n k _ => (piniRecA2B_savings n k).2.2.1.symm)
  norm_num at x y
  refine ⟨return_g.ratio plain_g ?_ ?_, return_g.ratio sparse_g ?_ ?_,
    return_g.ratio x ?_ ?_, return_w.ratio plain_w ?_ ?_, return_w.ratio sparse_w ?_ ?_,
    return_w.ratio y ?_ ?_⟩
  all_goals first
    | exact fun n hn => (plain_pos n hn).ne'
    | intro n hn; have := (pair_pos n).2 hn; positivity
    | intro k; have := one_le_ksRounds k; positivity

/-- Both limits for the mask input and for the full path with the sparse return.
The path has two mask inputs and one share-wise addition. -/
theorem conversion_factors :
    Factors (fun n k => (robustRecB2A n k).size) (fun n k => (piniRecB2A n k).size)
      (fun k => (54*(ksRounds k : ℝ)+1)/(21*ksRounds k+1)) (fun n => maskSlope n/inputSlope n) ∧
    Factors (fun n k => (robustRecB2A n k).randCount) (fun n k => (piniRecB2A n k).randCount)
      (fun k => (3*(ksRounds k : ℝ)+1/2)/(9/2*ksRounds k+1/2))
      (fun n => (2*(pairCount n : ℝ)+2*Product.pairs n)/(3*pairCount (n-1)+3*Product.pairs n)) ∧
    Factors (fun n k => (registeredBudget (robustRecB2A n k) (robustRecA2B n k)).gates)
      (fun n k => 2*(piniRecB2A n k).size+n+(sparseRecA2B n k).size)
      (fun k => (144*(ksRounds k : ℝ)+2)/(56*ksRounds k+2))
      (fun n => (2*maskSlope n+returnSlope n)/(2*inputSlope n+plainSlope n)) ∧
    Factors (fun n k => (registeredBudget (robustRecB2A n k) (robustRecA2B n k)).words)
      (fun n k => 2*(piniRecB2A n k).randCount+(sparseRecA2B n k).randCount)
      (fun k => (8*(ksRounds k : ℝ)+1)/(12*ksRounds k+1))
      (fun n => (6*(pairCount n : ℝ)+4*Product.pairs n)/
        (6*pairCount (n-1)+6*Product.pairs n+3*pairCount n)) := by
  refine ⟨mask_g.ratio input_g (fun k => by positivity) (fun n hn => (input_pos n hn).ne'),
    mask_w.ratio input_w (fun k => by positivity)
      (fun n hn => by have := root_pos n hn; positivity),?_,?_⟩
  · have h := (((mask_g.add mask_g).add line.flat).add return_g).ratio
      (((input_g.add input_g).add line.flat).add sparse_g)
      (fun k => by positivity)
      (fun n hn => by have := plain_pos n hn; have := input_pos n hn; positivity)
    simp only [id_eq] at h
    simp only [registeredBudget,addGadget_size]
    convert h using 1 <;> funext i <;> try funext k
    all_goals ring
  · have h := ((mask_w.add mask_w).add return_w).ratio
      ((input_w.add input_w).add sparse_w) (fun k => by positivity)
      (fun n hn => by have := root_pos n hn; positivity)
    simp only [registeredBudget, show ∀ n k, (addGadget n k).randCount = 0 from fun _ _ => rfl,
      Nat.add_zero]
    convert h using 1 <;> funext i <;> try funext k
    all_goals ring

private theorem change_denominator {u : ℕ → ℕ → ℕ} (h : Factors f g a b)
    (e : ∀ n k, 2 ≤ n → 2 ≤ k → u n k = g n k) : Factors f u a b 2 := by
  constructor
  · intro k hk
    apply (h.1 k (by omega)).congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [e n k hn hk]
  · intro n hn
    apply (h.2 n hn).congr'
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [e n k hn hk]

/-- Gate and random word factors of the direct addition. At widths zero
and one the compact circuit uses no words and its gate cost is linear. -/
theorem addition_factors :
    Factors (fun n k => (robustKsAdd n k).size) (fun n k => (compactAdd n k).size)
      (fun _ => 18/7) (fun n => (36*(Product.pairs n : ℝ)+17*n)/(14*Product.pairs n+5*n)) 2 ∧
    Factors (fun n k => (robustKsAdd n k).randCount) (fun n k => (compactAdd n k).randCount)
      (fun _ => 2/3) (fun _ => 2/3) 2 ∧
    ∀ k, k ≤ 1 → Tendsto
      (fun n => ((robustKsAdd n k).size : ℝ) / (compactAdd n k).size) atTop atTop := by
  have g := (root_limit.weight 14 0).add (line.weight 5 2)
  have w := root_limit.weight 3 0
  norm_num at g w
  refine ⟨?_,?_,?_⟩
  · have h := direct_g.ratio g (fun k => by have := one_le_ksRounds k; positivity)
      (fun n hn => by positivity)
    have t := change_denominator (u := fun n k => (compactAdd n k).size) h
      (fun n k hn hk => by rw [(compactAdd_cost n k hn hk).1,compact_node]; simp [Product.pairs])
    refine ⟨fun k hk => ?_, t.2⟩
    convert t.1 k hk using 1
    have := one_le_ksRounds k
    field_simp
    ring
  · have h := direct_w.ratio w (fun k => by have := one_le_ksRounds k; positivity)
      (fun n hn => by have := root_pos n hn; positivity)
    have t := change_denominator (u := fun n k => (compactAdd n k).randCount) h
      (fun n k hn hk => by rw [(compactAdd_cost n k hn hk).2]; simp [Product.pairs])
    constructor
    · intro k hk
      convert t.1 k hk using 1
      have := one_le_ksRounds k
      field_simp
    · intro n hn
      convert t.2 n hn using 1
      have := root_pos n hn
      field_simp
  · intro k hk
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(compactAdd_cost_small n k (.inl hk)).1,le_div_iff₀ (by positivity),← sq,
      (registered_accounts n k).1]
    have h := one_le_ksRounds k
    have := Nat.mul_le_mul_right (Product.pairs n) (show 2 ≤ 36*ksRounds k by omega)
    have := Nat.mul_le_mul_right n (show 1 ≤ 17*ksRounds k+4 by omega)
    exact_mod_cast (show n^2 ≤ 36*ksRounds k*Product.pairs n+(17*ksRounds k+4)*n by
      have q : 2*Product.pairs n+n = n^2 := Rec.pairs n
      omega)

end Masking.PINIJoined
