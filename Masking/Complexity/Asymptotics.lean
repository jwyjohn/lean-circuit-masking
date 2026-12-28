/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic cost of gadget families

A gadget family has one gadget for each number of shares `n`.
Its cost is a function `ℕ → ℕ`. A word-level family has a second parameter: the word size `k`.

This file connects cost functions with the asymptotic notation of Mathlib.

## Main definitions

* `Masking.IsBigOAtTop f g`: `f = O(g)` for `n → ∞`.
* `Masking.IsThetaAtTop f g`: `f = Θ(g)` for `n → ∞`.
* `Masking.IsPolyBounded f`: `f = O(n ^ d)` for some `d`.
* `Masking.KIndependent cost`: the cost `cost n k` does not depend on the word size `k`.
* `Masking.KLinear cost`: the cost `cost n k` is at most linear in the word size `k`.
-/

@[expose] public section

namespace Masking

open Asymptotics Filter

/-- `f = O(g)` for `n → ∞`. -/
def IsBigOAtTop (f g : ℕ → ℕ) : Prop :=
  (fun n => (f n : ℝ)) =O[atTop] fun n => (g n : ℝ)

/-- `f = Θ(g)` for `n → ∞`. -/
def IsThetaAtTop (f g : ℕ → ℕ) : Prop :=
  (fun n => (f n : ℝ)) =Θ[atTop] fun n => (g n : ℝ)

/-- `f` has a polynomial bound. -/
def IsPolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, IsBigOAtTop f fun n => n ^ d

/-- The cost does not depend on the word size `k`. -/
def KIndependent (cost : ℕ → ℕ → ℕ) : Prop :=
  ∀ n k k', cost n k = cost n k'

/-- For each number of shares, the cost is at most linear in the word size `k`. -/
def KLinear (cost : ℕ → ℕ → ℕ) : Prop :=
  ∀ n, ∃ a b : ℕ, ∀ k, cost n k ≤ a * k + b

/-! ### Elementary forms -/

/-- `f = O(g)` exactly when `f n ≤ C * g n` for all large `n`. -/
theorem isBigOAtTop_iff (f g : ℕ → ℕ) :
    IsBigOAtTop f g ↔ ∃ C N : ℕ, ∀ n, N ≤ n → f n ≤ C * g n := by
  simp only [IsBigOAtTop, isBigO_iff, Real.norm_natCast, eventually_atTop]
  constructor
  · rintro ⟨c, N, h⟩
    obtain ⟨C, hC⟩ := exists_nat_ge c
    refine ⟨C, N, fun n hn => ?_⟩
    have h' := (h n hn).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    exact_mod_cast h'
  · rintro ⟨C, N, h⟩
    exact ⟨C, N, fun n hn => by exact_mod_cast h n hn⟩

/-- `f = Θ(g)` exactly when `f = O(g)` and `g = O(f)`. -/
theorem isThetaAtTop_iff (f g : ℕ → ℕ) :
    IsThetaAtTop f g ↔ IsBigOAtTop f g ∧ IsBigOAtTop g f := by
  rfl

theorem IsBigOAtTop.refl (f : ℕ → ℕ) : IsBigOAtTop f f := by
  exact isBigO_refl _ _

theorem IsBigOAtTop.trans {f g h : ℕ → ℕ} (hfg : IsBigOAtTop f g) (hgh : IsBigOAtTop g h) :
    IsBigOAtTop f h := by
  exact IsBigO.trans hfg hgh

theorem IsBigOAtTop.add {f₁ f₂ g : ℕ → ℕ} (h₁ : IsBigOAtTop f₁ g) (h₂ : IsBigOAtTop f₂ g) :
    IsBigOAtTop (fun n => f₁ n + f₂ n) g := by
  simpa only [IsBigOAtTop, Nat.cast_add] using IsBigO.add h₁ h₂

theorem IsBigOAtTop.mul {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : IsBigOAtTop f₁ g₁)
    (h₂ : IsBigOAtTop f₂ g₂) : IsBigOAtTop (fun n => f₁ n * f₂ n) (fun n => g₁ n * g₂ n) := by
  simpa only [IsBigOAtTop, Nat.cast_mul] using IsBigO.mul h₁ h₂

theorem isBigOAtTop_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) : IsBigOAtTop f g := by
  exact (isBigOAtTop_iff _ _).mpr ⟨1, 0, fun n _ => by simpa using h n⟩

theorem IsThetaAtTop.symm {f g : ℕ → ℕ} (h : IsThetaAtTop f g) : IsThetaAtTop g f := by
  exact IsTheta.symm h

theorem IsThetaAtTop.trans {f g h : ℕ → ℕ} (hfg : IsThetaAtTop f g) (hgh : IsThetaAtTop g h) :
    IsThetaAtTop f h := by
  exact IsTheta.trans hfg hgh

/-! ### Polynomial bounds and exponential growth -/

theorem isPolyBounded_pow (d : ℕ) : IsPolyBounded fun n => n ^ d := by
  exact ⟨d, IsBigOAtTop.refl _⟩

theorem IsPolyBounded.add {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hp (i : ℕ) (hi : i ≤ max a b) :
      IsBigOAtTop (fun n => n ^ i) (fun n => n ^ max a b) := by
    refine (isBigOAtTop_iff _ _).mpr ⟨1, 1, fun n hn => ?_⟩
    rw [one_mul]
    exact Nat.pow_le_pow_right hn hi
  exact ⟨max a b, (ha.trans (hp a (le_max_left _ _))).add (hb.trans (hp b (le_max_right _ _)))⟩

theorem IsPolyBounded.mul {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, by simpa only [pow_add] using ha.mul hb⟩

/-- The function `2 ^ n` has no polynomial bound. -/
theorem not_isPolyBounded_two_pow : ¬ IsPolyBounded fun n => 2 ^ n := by
  rintro ⟨d, h⟩
  have hsmall := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) one_lt_two
  apply hsmall.not_isBigO
  · apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_ne_zero d (Nat.cast_ne_zero.mpr hn.ne')
  · simpa only [IsBigOAtTop, Nat.cast_pow, Nat.cast_ofNat] using h

/-- A function of the order `2 ^ n` has no polynomial bound. -/
theorem not_isPolyBounded_of_isThetaAtTop_two_pow {f : ℕ → ℕ}
    (h : IsThetaAtTop f fun n => 2 ^ n) : ¬ IsPolyBounded f := by
  rintro ⟨d, hd⟩
  exact not_isPolyBounded_two_pow ⟨d, IsBigOAtTop.trans h.2 hd⟩

/-- With positive leading coefficient `C`, a linear correction to `C * 2 ^ n`
preserves exponential growth when the formula holds from index `N` onwards. -/
theorem isThetaAtTop_two_pow_of_eventual_closed_form (T : ℕ → ℕ) (C a c N : ℕ) (hC : 0 < C)
    (h : ∀ n, N ≤ n → T n + a * n + c = C * 2 ^ n) : IsThetaAtTop T fun n => 2 ^ n := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  refine ⟨⟨C, N, fun n hn => by have := h n hn; omega⟩, ?_⟩
  have hstart : ∃ m, max N 1 ≤ m ∧ 2 * (a * m + c) ≤ 2 ^ m := by
    by_contra! hsmall
    apply not_isPolyBounded_two_pow
    refine ⟨1, (isBigOAtTop_iff _ _).mpr ⟨2 * (a + c), max N 1, fun n hn => ?_⟩⟩
    have hcn := Nat.le_mul_of_pos_right c (show 0 < n by omega)
    rw [pow_one, mul_assoc, add_mul]
    have := hsmall n hn
    omega
  obtain ⟨m, hm, hbase⟩ := hstart
  refine ⟨2, m, fun n hn => ?_⟩
  have hlin : 2 * (a * n + c) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact hbase
    | succ n hn ih =>
      rw [pow_succ, Nat.mul_succ]
      have := Nat.le_mul_of_pos_right a (show 0 < n by omega)
      omega
  have he := h n (by omega)
  have := Nat.le_mul_of_pos_left (2 ^ n) hC
  omega

/-- If `0 < C` and `T n + a * n + c = C * 2 ^ n` for positive `n`, then `T` has order `2 ^ n`. -/
theorem isThetaAtTop_two_pow_of_closed_form (T : ℕ → ℕ) (C a c : ℕ) (hC : 0 < C)
    (h : ∀ n, 1 ≤ n → T n + a * n + c = C * 2 ^ n) : IsThetaAtTop T fun n => 2 ^ n := by
  exact isThetaAtTop_two_pow_of_eventual_closed_form T C a c 1 hC h

/-! ### Dependence on the word size -/

theorem KIndependent.kLinear {cost : ℕ → ℕ → ℕ} (h : KIndependent cost) : KLinear cost := by
  exact fun n => ⟨0, cost n 0, fun k => by simp [h n k 0]⟩

theorem kIndependent_iff (cost : ℕ → ℕ → ℕ) :
    KIndependent cost ↔ ∃ f : ℕ → ℕ, ∀ n k, cost n k = f n := by
  constructor
  · exact fun h => ⟨fun n => cost n 0, fun n k => h n k 0⟩
  · rintro ⟨f, hf⟩ n k k'
    exact (hf n k).trans (hf n k').symm

end Masking
