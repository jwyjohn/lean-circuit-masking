/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecificLimits.Basic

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
  sorry

/-- `f = Θ(g)` exactly when `f = O(g)` and `g = O(f)`. -/
theorem isThetaAtTop_iff (f g : ℕ → ℕ) :
    IsThetaAtTop f g ↔ IsBigOAtTop f g ∧ IsBigOAtTop g f := by
  sorry

theorem IsBigOAtTop.refl (f : ℕ → ℕ) : IsBigOAtTop f f := by
  sorry

theorem IsBigOAtTop.trans {f g h : ℕ → ℕ} (hfg : IsBigOAtTop f g) (hgh : IsBigOAtTop g h) :
    IsBigOAtTop f h := by
  sorry

theorem IsBigOAtTop.add {f₁ f₂ g : ℕ → ℕ} (h₁ : IsBigOAtTop f₁ g) (h₂ : IsBigOAtTop f₂ g) :
    IsBigOAtTop (fun n => f₁ n + f₂ n) g := by
  sorry

theorem IsBigOAtTop.mul {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : IsBigOAtTop f₁ g₁)
    (h₂ : IsBigOAtTop f₂ g₂) : IsBigOAtTop (fun n => f₁ n * f₂ n) (fun n => g₁ n * g₂ n) := by
  sorry

theorem isBigOAtTop_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) : IsBigOAtTop f g := by
  sorry

theorem IsThetaAtTop.symm {f g : ℕ → ℕ} (h : IsThetaAtTop f g) : IsThetaAtTop g f := by
  sorry

theorem IsThetaAtTop.trans {f g h : ℕ → ℕ} (hfg : IsThetaAtTop f g) (hgh : IsThetaAtTop g h) :
    IsThetaAtTop f h := by
  sorry

/-! ### Polynomial bounds and exponential growth -/

theorem isPolyBounded_pow (d : ℕ) : IsPolyBounded fun n => n ^ d := by
  sorry

theorem IsPolyBounded.add {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded fun n => f n + g n := by
  sorry

theorem IsPolyBounded.mul {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded fun n => f n * g n := by
  sorry

/-- The function `2 ^ n` has no polynomial bound. -/
theorem not_isPolyBounded_two_pow : ¬ IsPolyBounded fun n => 2 ^ n := by
  sorry

/-- A function of the order `2 ^ n` has no polynomial bound. -/
theorem not_isPolyBounded_of_isThetaAtTop_two_pow {f : ℕ → ℕ}
    (h : IsThetaAtTop f fun n => 2 ^ n) : ¬ IsPolyBounded f := by
  sorry

/-- A cost with the closed form `T n + a * n + c = C * 2 ^ n` has the order `2 ^ n`. -/
theorem isThetaAtTop_two_pow_of_closed_form (T : ℕ → ℕ) (C a c : ℕ) (hC : 0 < C)
    (h : ∀ n, 1 ≤ n → T n + a * n + c = C * 2 ^ n) : IsThetaAtTop T fun n => 2 ^ n := by
  sorry

/-! ### Dependence on the word size -/

theorem KIndependent.kLinear {cost : ℕ → ℕ → ℕ} (h : KIndependent cost) : KLinear cost := by
  sorry

theorem kIndependent_iff (cost : ℕ → ℕ → ℕ) :
    KIndependent cost ↔ ∃ f : ℕ → ℕ, ∀ n k, cost n k = f n := by
  sorry

end Masking
