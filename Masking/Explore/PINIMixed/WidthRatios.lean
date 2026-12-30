/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ShareRatios

/-!
# Registered to direct cost ratios at a fixed share count

Each count is affine in the number of prefix rounds. A constant
saving for the sparse implementation leaves the same limiting ratio.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv PINIConv.Direct Pipeline Pipeline.Interval Filter
open scoped Topology

private theorem slope {f : ℕ → ℕ} (a b c : ℕ)
    (e : ∀ k, f k + b = a*ksRounds k + c) :
    Tendsto (fun k => (f k : ℝ) / ksRounds k) atTop (𝓝 (a : ℝ)) := by
  have h : Tendsto ksRounds atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_gt_atTop (2^m+1)] with k hk
    have t := le_two_pow_ksRounds k
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^m < 2^ksRounds k)).le
  have q := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((c : ℝ)-b)).comp h
  have z := q.const_add (a : ℝ)
  rw [add_zero] at z
  apply z.congr'
  filter_upwards with k
  have hz : 0 < ksRounds k := one_le_ksRounds k
  have eq : (f k : ℝ) + b = a*(ksRounds k : ℝ) + c := by exact_mod_cast e k
  rw [Function.comp_apply,eq_sub_of_add_eq eq,add_sub_assoc,add_div,
    mul_div_cancel_right₀ _ (by positivity : (ksRounds k : ℝ) ≠ 0)]

private theorem quotient {f g : ℕ → ℕ} {a b : ℕ}
    (hf : Tendsto (fun k => (f k : ℝ) / ksRounds k) atTop (𝓝 (a : ℝ)))
    (hg : Tendsto (fun k => (g k : ℝ) / ksRounds k) atTop (𝓝 (b : ℝ))) (hb : 0 < b) :
    Tendsto (fun k => (f k : ℝ) / g k) atTop (𝓝 ((a : ℝ)/b)) := by
  apply (hf.div hg (by positivity)).congr'
  filter_upwards with k
  have hz : 0 < ksRounds k := one_le_ksRounds k
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (ksRounds k : ℝ) ≠ 0)]

/-- At every nontrivial share count the registered tree uses two thirds
of the direct random words, including at width zero. -/
theorem robustRecA2B_word_ratios (n k : ℕ) (hn : 2 ≤ n) :
    ((robustRecA2B n k).randCount : ℝ) / (piniRecA2B n k).randCount = 2/3 ∧
    ((robustRecA2B n k).randCount : ℝ) / (sparseRecA2B n k).randCount = 2/3 := by
  have p := (pair_pos n).mpr hn
  have j : 0 < ksRounds k := one_le_ksRounds k
  rw [(sparseRecA2B_savings n k).2,piniRecA2B_randCount_eq,(countsA n k).2.2,and_self]
  push_cast
  field_simp

/-- Limiting A2B ratios at fixed share count. Each gate ratio includes
the registers needed for the short leaves. -/
theorem robustRecA2B_width_limits (n : ℕ) (hn : 2 ≤ n) :
    let a := 36*pairCount n + 17*mass n + 2*short n
    let b := 14*pairCount n + 5*mass n
    Tendsto (fun k => ((robustRecA2B n k).size : ℝ) / (piniRecA2B n k).size)
      atTop (𝓝 ((a : ℝ)/b)) ∧
    Tendsto (fun k => ((robustRecA2B n k).size : ℝ) / (sparseRecA2B n k).size)
      atTop (𝓝 ((a : ℝ)/b)) ∧
    Tendsto (fun k => ((robustRecA2B n k).randCount : ℝ) / (piniRecA2B n k).randCount)
      atTop (𝓝 (2/3)) ∧
    Tendsto (fun k => ((robustRecA2B n k).randCount : ℝ) / (sparseRecA2B n k).randCount)
      atTop (𝓝 (2/3)) := by
  have p := (pair_pos n).mpr hn
  have c := slope (f := fun k => (robustRecA2B n k).size)
    (36*pairCount n + 17*mass n + 2*short n) 0 (2*short n)
    (by intro k; rw [(countsA n k).1,Prefix.addDepth]; ring)
  refine ⟨quotient c (slope _ 0 (2*mass n+(n-1)) ?_) (by positivity),
    quotient c (slope _ (leftCount n) (2*mass n+(n-1)) ?_) (by positivity),?_,?_⟩
  · intro k
    rw [piniRecA2B_size_eq]
    ring
  · intro k
    rw [(sparseRecA2B_savings n k).1,piniRecA2B_size_eq]
    ring
  · simp_rw [fun k => (robustRecA2B_word_ratios n k hn).1]
    exact tendsto_const_nhds
  · simp_rw [fun k => (robustRecA2B_word_ratios n k hn).2]
    exact tendsto_const_nhds

/-- Limiting B2A ratios at fixed share count. The direct circuit converts
one fewer leaf. The registered circuit delays the input and the tail outputs. -/
theorem robustRecB2A_width_limits (n : ℕ) (hn : 2 ≤ n) :
    let p := Product.pairs n
    let f := pairCount n + p
    let g := pairCount (n-1) + p
    let a := 36*f + 17*(mass n+n) + 2*delaysB n
    let b := 14*g + 5*(mass (n-1)+n)
    Tendsto (fun k => ((robustRecB2A n k).size : ℝ) / (piniRecB2A n k).size)
      atTop (𝓝 ((a : ℝ)/b)) ∧
    Tendsto (fun k => ((robustRecB2A n k).randCount : ℝ) / (piniRecB2A n k).randCount)
      atTop (𝓝 (((2*f : ℕ) : ℝ)/(3*g : ℕ))) := by
  let p := Product.pairs n
  have hp : 0 < Product.pairs n := by
    have : 2 ≤ n * (n-1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold Product.pairs
    omega
  dsimp only
  refine ⟨quotient (slope _ 0 (2*delaysB n+5*n+4*(n-1)+n^2) ?_)
    (slope _ 0 (2*(mass (n-1)+n)+3*(n-1)+2*(p-3)) ?_) (by positivity),
    quotient (slope _ 0 (n-1+p) ?_) (slope _ 0 (n-1+(p-3)) ?_) (by positivity)⟩
  · intro k
    rw [(countsB n k).1,Prefix.addDepth]
    ring
  · intro k
    rw [(directB n k hn).1]
    unfold p
    ring
  · intro k
    rw [(countsB n k).2.2]
    unfold p
    ring
  · intro k
    rw [(directB n k hn).2]
    unfold p
    ring

/-- At zero and one shares the direct programs have zero costs. All
six real quotients are identically zero by the convention for division. -/
theorem direct_ratios_small (n k : ℕ) (hn : n ≤ 1) :
    let a := robustRecA2B n k
    let b := robustRecB2A n k
    let x := piniRecA2B n k
    let y := piniRecB2A n k
    let s := sparseRecA2B n k
    (a.size : ℝ)/x.size = 0 ∧ (a.size : ℝ)/s.size = 0 ∧ (b.size : ℝ)/y.size = 0 ∧
    (a.randCount : ℝ)/x.randCount = 0 ∧ (a.randCount : ℝ)/s.randCount = 0 ∧
    (b.randCount : ℝ)/y.randCount = 0 := by
  have hp : pairCount n = 0 := Nat.eq_zero_of_not_pos (mt (pair_pos n).mp (by omega))
  have hm : mass n = 0 := by interval_cases n <;> decide
  have ha : (piniRecA2B n k).size = 0 := by
    simp [piniRecA2B_size_eq,hp,hm,Nat.sub_eq_zero_of_le hn]
  have hs : (sparseRecA2B n k).size = 0 := by have := (sparseRecA2B_savings n k).1; omega
  simp [ha,hs,piniRecA2B_randCount_eq,hp,(sparseRecA2B_savings n k).2,
    piniRecB2A_size,piniRecB2AGates,piniRecB2A_randCount,piniRecB2ARand,show ¬2 ≤ n by omega]

end Masking.PINIMixed
