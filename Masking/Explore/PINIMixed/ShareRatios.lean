/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.MaskDirect
public import Masking.Explore.PINIConv.PriceLimits

/-!
# Registered to direct cost ratios at a fixed width

The total length of the internal blocks plus the number of short
leaves is the share count times the height. The pair limit makes
both terms negligible on the quadratic scale.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv PINIConv.Direct Pipeline Filter
open scoped Topology

namespace Pipeline.Interval

private theorem filled (h n : ℕ) (e : Fits n h) :
    mass n + (2^h-n) = n*h := by
  induction h generalizing n with
  | zero =>
    have : n = 1 := by unfold Fits at e; norm_num at e; omega
    subst n
    decide
  | succ h ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨hl,hr⟩ := split hn e
      have a := ih _ hl
      have b := ih _ hr
      have m : n/2*h + (n-n/2)*h = n*h := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
      rw [← tree_mass,Rec.treeSum_split _ hn,tree_mass,tree_mass,id_eq,pow_succ,Nat.mul_succ n h]
      unfold Fits at hl hr
      omega
    have hp : 2^h ≥ 1 := Nat.two_pow_pos _
    unfold Fits at e
    rw [pow_succ] at e
    have he : 2^h = 2^0 := by rw [pow_zero]; omega
    have hh := Nat.pow_right_injective (by decide : 2 ≤ 2) he
    rw [hh,show n = 1 by omega]
    decide

/-- Sum of internal block lengths with one extra unit for each short leaf. -/
theorem mass_short (n : ℕ) : mass n + short n = n*Nat.clog 2 n := by
  by_cases hn : 0 < n
  · have e := fits_clog hn
    rw [short,min_eq_right (by unfold Fits at e; omega)]
    exact filled _ _ e
  rw [show n = 0 by omega]
  decide

private def Rate (f : ℕ → ℕ) (x : ℝ) :=
  Tendsto (fun n => (f n : ℝ) / (n : ℝ)^2) atTop (𝓝 x)

variable {f g u : ℕ → ℕ} {x y : ℝ}

private theorem Rate.plus (hf : Rate f x) (hg : Rate g y) :
    Rate (fun n => f n + g n) (x+y) := by
  unfold Rate at *
  simpa only [Nat.cast_add,add_div] using hf.add hg

private theorem Rate.times (hf : Rate f x) (c : ℕ) :
    Rate (fun n => c * f n) (c*x) := by
  unfold Rate at *
  simpa only [Nat.cast_mul,mul_div_assoc] using hf.const_mul (c : ℝ)

private theorem Rate.transfer (hf : Rate f x) (e : ∀ n, 2 ≤ n → f n = g n) : Rate g x := by
  apply Tendsto.congr' _ hf
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [e n hn]

private theorem Rate.rest (hf : Rate f x) (hg : Rate g y) (e : ∀ n, f n = g n + u n) :
    Rate u (x-y) := by
  unfold Rate at *
  apply (hf.sub hg).congr'
  filter_upwards with n
  simp only [e n,Nat.cast_add,add_div,add_sub_cancel_left]

private theorem Rate.smaller (hf : Rate f 0) (e : ∀ n, g n ≤ f n) : Rate g 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => by positivity)
    (.of_forall fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (e n)) (by positivity))

private theorem Rate.ratio (hf : Rate f x) (hg : Rate g y) (hy : y ≠ 0) :
    Tendsto (fun n => (f n : ℝ) / g n) atTop (𝓝 (x/y)) := by
  unfold Rate at *
  apply (hf.div hg hy).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (n : ℝ)^2 ≠ 0)]

private theorem squareRate : Rate (fun n => n^2) 1 := by
  apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Nat.cast_pow,div_self (by positivity : (n : ℝ)^2 ≠ 0)]

private theorem pairRate : Rate pairCount 1 := Price.pair_limit

private theorem deficit : Rate (fun n => n^2 - pairCount n) 0 := by
  have h := squareRate.rest (u := fun n => n^2 - pairCount n) pairRate (by
    intro n
    have := Direct.squares n
    omega)
  rwa [sub_self] at h

private theorem linear : Rate (fun n => n) 0 := by
  apply deficit.smaller
  intro n
  have h := pair_partition n
  rw [tree_pairs] at h
  have e := ISW.pairs_count n
  rw [CGV.pairs_length] at e
  have := Rec.pairs n
  omega

private theorem predRate : Rate (fun n => n-1) 0 := linear.smaller (fun n => Nat.sub_le n _)

private theorem massRate : Rate mass 0 := by
  have h := deficit.times 2
  rw [mul_zero] at h
  exact h.smaller fun n => by have := Direct.squares n; omega

private theorem leftRate : Rate leftCount 0 := by
  apply deficit.smaller
  intro n
  have h := pair_partition n
  rw [tree_pairs] at h
  have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [pow_two]
  omega

private theorem tailRate : Rate (fun n => pairCount (n-1)) 1 := by
  have h := linear.times 2
  rw [mul_zero] at h
  have l : Rate (fun n => pairCount n - pairCount (n-1)) 0 :=
    h.smaller fun n => by have := prev n; omega
  have r := pairRate.rest (u := fun n => pairCount (n-1)) l (fun n => by
    have := prev n
    omega)
  rwa [sub_zero] at r

private theorem shortRate : Rate short 0 := linear.smaller (fun _ => min_le_left _ _)

private theorem delayRate : Rate delaysB 0 := by
  have h := shortRate.plus (((massRate.plus shortRate).times 2).plus linear)
  simp only [mul_zero,add_zero] at h
  apply h.smaller
  intro n
  rw [mass_short,delaysB,Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_right (Nat.clog 2 n) (Nat.sub_le n 1)
  omega

private theorem rootRate : Rate Product.pairs (1/2) := by
  have h := squareRate.rest (u := fun n => 2*Product.pairs n) linear (fun n => by
    rw [Nat.add_comm]
    exact (Rec.pairs n).symm)
  rw [sub_zero] at h
  unfold Rate at h
  apply (h.div_const 2).congr'
  filter_upwards with n
  push_cast
  ring

private theorem foldRate : Rate (fun n => Product.pairs n - 3) (1/2) := by
  have s : Rate (fun n => min (Product.pairs n) 3) 0 := by
    have h := linear.times 3
    rw [mul_zero] at h
    apply h.smaller
    intro n
    cases n with
    | zero => decide
    | succ n => omega
  have h := rootRate.rest (u := fun n => Product.pairs n - 3) s (by intro n; omega)
  rwa [sub_zero] at h

private theorem aGates (k : ℕ) :
    Rate (fun n => (robustRecA2B n k).size) (36*ksRounds k) ∧
    Rate (fun n => (piniRecA2B n k).size) (14*ksRounds k) ∧
    Rate (fun n => (sparseRecA2B n k).size) (14*ksRounds k) := by
  let j := ksRounds k
  have c := ((pairRate.times (36*j)).plus (massRate.times (17*j))).plus
    (shortRate.times (Prefix.addDepth k))
  have a := ((pairRate.times (14*j)).plus (massRate.times (5*j+2))).plus predRate
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_one,mul_zero,add_zero] at c a
  have dense : Rate (fun n => (piniRecA2B n k).size) (14*ksRounds k) :=
    a.transfer (fun n _ => (piniRecA2B_size_eq n k).symm)
  refine ⟨c.transfer fun n _ => (countsA n k).1.symm,dense,?_⟩
  have h := dense.rest (u := fun n => (sparseRecA2B n k).size) leftRate (fun n => by
    rw [Nat.add_comm,(sparseRecA2B_savings n k).1])
  rwa [sub_zero] at h

private theorem aWords (k : ℕ) :
    Rate (fun n => (robustRecA2B n k).randCount) (2*ksRounds k) ∧
    Rate (fun n => (piniRecA2B n k).randCount) (3*ksRounds k) ∧
    Rate (fun n => (sparseRecA2B n k).randCount) (3*ksRounds k) := by
  have c := pairRate.times (2*ksRounds k)
  have a := pairRate.times (3*ksRounds k)
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_one] at c a
  exact ⟨c.transfer fun n _ => (countsA n k).2.2.symm,
    a.transfer fun n _ => (piniRecA2B_randCount_eq n k).symm,
    a.transfer fun n _ => ((sparseRecA2B_savings n k).2.trans (piniRecA2B_randCount_eq n k)).symm⟩

private theorem bGates (k : ℕ) :
    Rate (fun n => (robustRecB2A n k).size) (54*ksRounds k+1) ∧
    Rate (fun n => (piniRecB2A n k).size) (21*ksRounds k+1) := by
  let j := ksRounds k
  have c := ((((((pairRate.plus rootRate).times (36*j)).plus
    ((massRate.plus linear).times (17*j))).plus (delayRate.times (Prefix.addDepth k))).plus
    (linear.times 5)).plus (predRate.times 4)).plus squareRate
  have d : Rate (fun n => mass (n-1)) 0 := massRate.smaller (fun n => (prev n).2.2)
  have b := ((((tailRate.plus rootRate).times (14*j)).plus
    ((d.plus linear).times (5*j+2))).plus (predRate.times 3)).plus (foldRate.times 2)
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_zero,add_zero] at c b
  rw [show 36*(j : ℝ)*(1+1/2)+1 = 54*j+1 by ring] at c
  rw [show 14*(j : ℝ)*(1+1/2)+2*(1/2) = 21*j+1 by ring] at b
  exact ⟨c.transfer fun n _ => (countsB n k).1.symm,
    b.transfer fun n hn => (directB n k hn).1.symm⟩

private theorem bWords (k : ℕ) :
    Rate (fun n => (robustRecB2A n k).randCount) ((6*ksRounds k+1)/2) ∧
    Rate (fun n => (piniRecB2A n k).randCount) ((9*ksRounds k+1)/2) := by
  let j := ksRounds k
  have c := (((pairRate.plus rootRate).times (2*j)).plus predRate).plus rootRate
  have b := (((tailRate.plus rootRate).times (3*j)).plus predRate).plus foldRate
  simp only [Nat.cast_mul,Nat.cast_ofNat,add_zero] at c b
  rw [show 2*(j : ℝ)*(1+1/2)+1/2 = (6*j+1)/2 by ring] at c
  rw [show 3*(j : ℝ)*(1+1/2)+1/2 = (9*j+1)/2 by ring] at b
  exact ⟨c.transfer fun n _ => (countsB n k).2.2.symm,
    b.transfer fun n hn => (directB n k hn).2.symm⟩

end Pipeline.Interval
open Pipeline.Interval

/-- Ratios of registered to direct A2B costs as the share count grows. -/
theorem robustRecA2B_share_limits (k : ℕ) :
    Tendsto (fun n => ((robustRecA2B n k).size : ℝ) / (piniRecA2B n k).size)
      atTop (𝓝 (18/7)) ∧
    Tendsto (fun n => ((robustRecA2B n k).size : ℝ) / (sparseRecA2B n k).size)
      atTop (𝓝 (18/7)) ∧
    Tendsto (fun n => ((robustRecA2B n k).randCount : ℝ) / (piniRecA2B n k).randCount)
      atTop (𝓝 (2/3)) ∧
    Tendsto (fun n => ((robustRecA2B n k).randCount : ℝ) / (sparseRecA2B n k).randCount)
      atTop (𝓝 (2/3)) := by
  have h : 0 < ksRounds k := one_le_ksRounds k
  obtain ⟨c,a,s⟩ := aGates k
  obtain ⟨w,d,t⟩ := aWords k
  rw [show (18/7 : ℝ) = 36*ksRounds k/(14*ksRounds k : ℝ) by field_simp; ring,
    show (2/3 : ℝ) = 2*ksRounds k/(3*ksRounds k : ℝ) by field_simp]
  exact ⟨c.ratio a (by positivity),c.ratio s (by positivity),
    w.ratio d (by positivity),w.ratio t (by positivity)⟩

/-- Ratios of registered to direct B2A costs as the share count grows.
The final addition and refresh contribute to the leading terms. -/
theorem robustRecB2A_share_limits (k : ℕ) :
    let j := (ksRounds k : ℝ)
    Tendsto (fun n => ((robustRecB2A n k).size : ℝ) / (piniRecB2A n k).size)
      atTop (𝓝 ((54*j+1)/(21*j+1))) ∧
    Tendsto (fun n => ((robustRecB2A n k).randCount : ℝ) / (piniRecB2A n k).randCount)
      atTop (𝓝 ((6*j+1)/(9*j+1))) := by
  obtain ⟨c,b⟩ := bGates k
  obtain ⟨w,d⟩ := bWords k
  have h := w.ratio d (by positivity)
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact ⟨c.ratio b (by positivity),h⟩

end Masking.PINIMixed
