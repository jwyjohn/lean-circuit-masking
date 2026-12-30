/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TapeBounds
public import Masking.Explore.PINIJoined.RegisterLimits
import Mathlib.Tactic.Linarith

/-!
# Ratios of the tape endpoints

Use the number of extra shares as the scale. Rounding the lower
endpoint changes the count by less than one word.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINILimits PINIMixed Filter Topology

variable {k : ℕ}

/-- For fixed width from two the ordinary upper endpoints eventually
equal the word counts of the two registered interval trees. -/
theorem eventual_tapes (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, a2bUpper n k = (robustRecA2B (n+1) k).randCount ∧
      b2aUpper n k = (robustRecB2A (n+1) k).randCount := by
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_add_atTop_nat 1).eventually (ksB2A_eventually_lt k)] with n hn h
  have he : markedUpper n k = id := by
    funext x
    simp [markedUpper, show ¬k ≤ 1 by omega, show n ≠ 1 by omega]
  have hc : cycleUpper n k = id := by
    funext x
    simp [cycleUpper,show n ≠ 2 by omega]
  rw [a2bUpper,b2aUpper,he,hc]
  simp only [id_eq]
  constructor
  · obtain ⟨_,_,_,_,h'⟩ := pair_a2b_interval (n := n) (by omega) hk
    unfold directA a2bWords at h'
    rw [(Pipeline.Interval.countsA _ _).2.2,(pairRecA2B_cost _ _).2]
    omega
  · have t := (robustRecB2A_vs_direct (n+1) k).2.2.1.mpr (.inl (by omega))
    have u := (piniRecB2A_lt_iff (n+1) k).2.2.2.mpr (by omega)
    have v := (recB2A_randCount_lt_ksB2A_iff (n+1) k).mpr (by omega)
    have w := h.2.2.1
    rw [bczB2A_randCount] at w
    exact min_eq_left (le_min (t.trans (u.trans (v.trans w))).le t.le)

private theorem lower_limit (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (wordLower n k : ℝ) / n) atTop (𝓝 (1 - 1/(k : ℝ))) := by
  have h := (tendsto_const_nhds (x := 1 - 1/(k : ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  have e : ∀ᶠ n : ℕ in atTop, 1 - 1/(k : ℝ) ≤ (wordLower n k : ℝ)/n ∧
      (wordLower n k : ℝ)/n ≤ 1 - 1/(k : ℝ) + 1/n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have kp : 0 < k := by omega
    have l : (k : ℝ) * ↑(n/k) ≤ n := by exact_mod_cast Nat.mul_div_le n k
    have u : (n : ℝ) < (k : ℝ) * ↑(n/k) + k := by
      exact_mod_cast (show n < k * (n/k) + k by
        have := Nat.div_add_mod n k
        have := Nat.mod_lt n kp
        omega)
    rw [wordLower,ite_eq_right (by omega),Nat.cast_sub (Nat.div_le_self _ _)]
    constructor <;> field_simp <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (e.mono fun _ a => a.1) (e.mono fun _ a => a.2)

/-- The endpoint ratio diverges. Dividing by the number of additional
shares gives the stated finite limit. -/
def TapeGap (k : ℕ) (u : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun n => (u n : ℝ) / wordLower n k / n) atTop (𝓝 (a / (1 - 1/(k : ℝ)))) ∧
  Tendsto (fun n => (u n : ℝ) / wordLower n k) atTop atTop

private theorem gap (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) {u f : ℕ → ℕ}
    (he : ∀ᶠ n in atTop, u n = f (n+1))
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)^2) atTop (𝓝 a)) :
    TapeGap k u a := by
  have p : 0 < 1 - 1/(k : ℝ) := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk')
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at ht
  have t := ((hf.comp (tendsto_add_atTop_nat 1)).mul (ht.pow 2)).div (lower_limit hk) p.ne'
  rw [one_pow,mul_one] at t
  have s : Tendsto (fun n => (u n : ℝ) / wordLower n k / n)
      atTop (𝓝 (a / (1 - 1/(k : ℝ)))) := by
    apply t.congr'
    filter_upwards [he,eventually_gt_atTop 0] with n hn h
    simp only [Pi.div_apply,Function.comp_apply,hn,Nat.cast_add,Nat.cast_one]
    rw [div_div_eq_mul_div]
    field_simp
  refine ⟨s,?_⟩
  apply (s.pos_mul_atTop (div_pos ha p) (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)

/-- Exact linear divergence of the four upper-to-lower ratios. -/
theorem tape_gap_limits (hk : 2 ≤ k) :
    let a := 2 * (ksRounds k : ℝ)
    let b := 3 * (ksRounds k : ℝ) + 1/2
    TapeGap k (fun n => a2bUpper n k) a ∧ TapeGap k (fun n => b2aUpper n k) b ∧
    TapeGap k (fun n => markedUpper n k (robustRecA2B (n+1) k).randCount) a ∧
    TapeGap k (fun n => markedUpper n k (robustRecB2A (n+1) k).randCount) b := by
  obtain ⟨x,y⟩ := marked_word_limits k
  have h := eventual_tapes hk
  have : 0 < ksRounds k := one_le_ksRounds k
  refine ⟨gap hk (by positivity) (h.mono fun _ e => e.1) x,
    gap hk (by positivity) (h.mono fun _ e => e.2) y,
    gap hk (by positivity) ?_ x,gap hk (by positivity) ?_ y⟩ <;>
    filter_upwards [eventually_gt_atTop 1] with n hn <;>
    simp [markedUpper,show ¬ k ≤ 1 by omega,show n ≠ 1 by omega]

end Masking.PINIJoined
