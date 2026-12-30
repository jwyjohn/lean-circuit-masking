/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Price
public import Masking.Explore.PINILimits.Minima
public import Masking.Explore.PINILimits.SmallUpper

/-!
# Upper endpoints for two shares

The arithmetic input refresh costs two gates. It gives SNI for the
shared-product circuit and for the three-bit PINI circuit.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits A2BCostAlt

/-- Exact costs of the sparse tree and of its SNI wrapper at two shares. -/
theorem sparse_two_cost (k : ℕ) :
    (sparseRecA2B 2 k).size = 24 * ksRounds k + 4 ∧
    (sparseRecA2B 2 k).randCount = 3 * ksRounds k ∧
    (strongSparseA2B 2 k).size = 24 * ksRounds k + 6 ∧
    (strongSparseA2B 2 k).randCount = 3 * ksRounds k + 1 := by
  have a := strongSparseA2B_savings 2 k
  have b := strongSparseA2B_cost 2 k
  have c := xorRecA2B_two_cost k
  rw [show Direct.pairCount 2 = 1 by decide] at a
  omega

/-- The best gate upper bound from the listed A2B circuits for `k ≥ 3`.
The Boolean flag requests SNI when true. -/
def gateUpper (strong : Bool) (k : ℕ) : ℕ :=
  if k = 3 then (if strong then 17 else 15) else Reuse.gates k + 2

private theorem reuse_bounds {k : ℕ} (hk : 4 ≤ k) :
    Reuse.gates k + 2 < 24 * ksRounds k + 4 ∧
    Reuse.gates k + 2 < 28 * ksRounds k - 1 ∧
    Reuse.gates k + 2 ≤ 5 * k + 5 ∧
    (Reuse.gates k + 2 = 5 * k + 5 ↔ k ≤ 7) := by
  have h := le_two_pow_ksRounds k
  have hr : 2 ≤ ksRounds k := by
    by_contra! e
    rw [show ksRounds k = 1 by have := one_le_ksRounds k; omega] at h
    norm_num at h
    omega
  have g := Reuse.gates_le k (ksRounds k) 1 (by omega)
  simp [Reuse.cost, show ksRounds k ≠ 0 by omega] at g
  refine ⟨by omega, by omega, ?_⟩
  by_cases hs : k ≤ 7
  · rcases show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega with rfl | rfl | rfl | rfl <;> decide
  have u := Reuse.gates_le k 1 ((k-1)/2) (by norm_num; omega)
  simp [Reuse.cost, show (k-1)/2 ≠ 0 by omega] at u
  omega

/-- From width three, the three-bit witness wins only at three. The refreshed
shared-product circuit wins from four. The order-one SNI circuit
`goubinA2BOneRand` ties that endpoint from four through seven. All
three prefix counts are strictly larger. This holds for both security classes. -/
theorem gate_candidate_widths (strong : Bool) {k : ℕ} (hk : 3 ≤ k) :
    let u := gateUpper strong k
    (u = (if strong then 17 else 15) ↔ k = 3) ∧
    (u = Reuse.gates k + 2 ↔ 4 ≤ k) ∧
    (u = 5*k+5 ↔ 4 ≤ k ∧ k ≤ 7) ∧ u ≤ 5*k+5 ∧
    u < 28*ksRounds k-1 ∧ u < 24*ksRounds k+7 ∧
    u < 24*ksRounds k + (if strong then 6 else 4) := by
  by_cases h : k = 3
  · subst k
    cases strong <;> decide
  obtain ⟨a,b,c,d⟩ := reuse_bounds (k := k) (by omega)
  have lower : 17 < Reuse.gates k + 2 := by
    have hm : rounds k (Reuse.exponent k) ≠ 0 := by
      have ht := rounds_le_iff k (Reuse.exponent k) 0
      rw [zero_mul] at ht
      omega
    rw [Reuse.gates, Reuse.cost, ite_eq_right hm]
    split <;> omega
  have hk' : 4 ≤ k := by omega
  dsimp only
  rw [gateUpper, ite_eq_right h]
  refine ⟨iff_of_false ?_ h, iff_of_true rfl hk', d.trans (and_iff_right hk').symm,
    c, b, by omega, ?_⟩ <;> split <;> omega

/-- The closed PINI interval at two shares, with the cheapest upper
endpoint among the stated conversions for each width from three. -/
theorem gate_intervals_five_joined {k : ℕ} (hk : 3 ≤ k) :
    5 ≤ piniA2BGateComplexity k ∧ piniA2BGateComplexity k ≤ ↑(gateUpper false k) ∧
    5 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 := by
  obtain ⟨a,b,c,d⟩ := gate_intervals_five hk
  refine ⟨a,?_,c,d⟩
  by_cases h : k = 3
  · subst k
    exact piniA2BGateComplexity_three_le
  simpa only [gateUpper, ite_eq_right h] using b

end Masking.PINIJoined
