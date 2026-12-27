/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Cost recurrences

A recursive gadget has a cost recurrence.
This file solves the recurrences that occur in the high-order conversion algorithms.

## Main statements

* `Masking.doubling_rec_unroll`: the solution of `T (n + 1) = 2 * T n + f n` as a sum.
* `Masking.doubling_rec_linear`: the closed form of `T (n + 1) = 2 * T n + a * (n + 1) + b`.
  This recurrence is the cost of an algorithm that calls itself two times and does a linear
  number of other operations.
* `Masking.linear_rec_quadratic`: the closed form of `T (n + 1) = T n + a * n + b`.
  This recurrence is the cost of an algorithm with a quadratic number of operations.
-/

@[expose] public section

namespace Masking

/-- The solution of `T (n + 1) = 2 * T n + f n` as a sum. -/
theorem doubling_rec_unroll (T f : ℕ → ℕ) (h : ∀ n, T (n + 1) = 2 * T n + f n) (n : ℕ) :
    T n = 2 ^ n * T 0 + ∑ i ∈ Finset.range n, 2 ^ (n - 1 - i) * f i := by
  sorry

/-- The closed form of `T (n + 1) = 2 * T n + a * (n + 1) + b`. -/
theorem doubling_rec_linear (T : ℕ → ℤ) (a b : ℤ)
    (h : ∀ n, T (n + 1) = 2 * T n + a * (n + 1) + b) (n : ℕ) :
    T n = (T 0 + 2 * a + b) * 2 ^ n - a * n - 2 * a - b := by
  sorry

/-- The closed form of `T (n + 1) = 2 * T n + a * (n + 1) + b` with a start at `n₀`. -/
theorem doubling_rec_linear_from (T : ℕ → ℤ) (a b : ℤ) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → T (n + 1) = 2 * T n + a * (n + 1) + b) (n : ℕ) (hn : n₀ ≤ n) :
    T n = (T n₀ + a * n₀ + 2 * a + b) * 2 ^ (n - n₀) - a * n - 2 * a - b := by
  sorry

/-- The closed form of `T (n + 1) = T n + a * n + b`. -/
theorem linear_rec_quadratic (T : ℕ → ℤ) (a b : ℤ) (h : ∀ n, T (n + 1) = T n + a * n + b)
    (n : ℕ) : 2 * T n = 2 * T 0 + a * n * (n - 1) + 2 * b * n := by
  sorry

/-- A doubling recurrence gives exponential growth: `T n ≥ 2 ^ n * T 0`. -/
theorem doubling_rec_lower (T f : ℕ → ℕ) (h : ∀ n, T (n + 1) = 2 * T n + f n) (n : ℕ) :
    2 ^ n * T 0 ≤ T n := by
  sorry

/-- A recurrence with one recursive call and a linear cost gives quadratic growth. -/
theorem linear_rec_upper (T : ℕ → ℕ) (a b : ℕ) (h : ∀ n, T (n + 1) ≤ T n + a * n + b) (n : ℕ) :
    T n ≤ T 0 + a * n * n + b * n := by
  sorry

end Masking
