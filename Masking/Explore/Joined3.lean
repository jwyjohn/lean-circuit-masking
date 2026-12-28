/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Bounds
public import Masking.Explore.A2BCost.Small
public import Masking.Gadgets.KoggeStone.A2B
public import Masking.Explore.A2BCostAlt.SerialProof

/-!
# Gate bounds for secure two-share arithmetic to Boolean conversion

The prefix and shared-product circuits bound the minimum over all word programs.
For programs without arithmetic, shifts and Boolean products give disjoint costs.
-/

@[expose] public section

namespace Masking.Joined

/-- The prefix circuit meets the two-share specification at every width. -/
theorem isSecureA2B_ksA2B (k : ℕ) : IsSecureA2B (ksA2B k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ksA2B_buildOk k),
    ksA2B_implements k, ksA2B_isProbingSecure k⟩

/-- The prefix circuit gives a finite upper bound. Subtraction takes place in ℕ. -/
theorem a2bGateComplexity_le_ks (k : ℕ) :
    a2bGateComplexity k ≤ ↑(28 * ksRounds k - 3 : ℕ) :=
  (a2bGateComplexity_le_iff k _).mpr ⟨_, isSecureA2B_ksA2B k, (ksA2B_size k).le⟩

/-- Choose the smaller of the shortened loop and the prefix circuit. -/
theorem a2bGateComplexity_le_min {k : ℕ} (hk : 3 ≤ k) :
    a2bGateComplexity k ≤ ↑(min (5 * k + 3) (28 * ksRounds k - 3) : ℕ) := by
  rw [min_def]
  split
  · exact a2bGateComplexity_le_short hk
  · exact a2bGateComplexity_le_ks k

/-- The prefix size first falls below the shortened loop bound at width 27. -/
theorem ksA2B_size_lt_shortBound_iff (k : ℕ) :
    (ksA2B k).size < 5 * k + 3 ↔ 27 ≤ k := by
  rw [ksA2B_size]
  constructor
  · intro h
    by_contra! hk
    have small : ∀ i : Fin 27, 5 * i.val + 3 ≤ 28 * ksRounds i.val - 3 := by decide
    exact (small ⟨k, hk⟩).not_gt h
  intro hk
  by_cases h : ksRounds k ≤ 5
  · omega
  obtain ⟨n, hn⟩ : ∃ n, ksRounds k = n + 1 := ⟨ksRounds k - 1, by omega⟩
  have hp : 2 ^ n < k - 1 := by
    apply Nat.pow_lt_of_lt_clog
    unfold ksRounds at hn h
    omega
  have bound (j : ℕ) (hj : 5 ≤ j) : 28 * (j + 1) ≤ 5 * 2 ^ j + 8 := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      rw [pow_succ]
      omega
  have := bound n (by omega)
  omega

/-- The natural representative of the minimum recovers its full extended value. -/
theorem a2bGateComplexity_natCast_toNat (k : ℕ) :
    ((a2bGateComplexity k).toNat : ℕ∞) = a2bGateComplexity k :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (a2bGateComplexity_le_ks k))

/-- The finite minimum is at most logarithmic in the word width. -/
theorem a2bGateComplexity_isBigOAtTop :
    IsBigOAtTop (fun k => (a2bGateComplexity k).toNat) (fun k => Nat.log 2 k) := by
  refine IsBigOAtTop.trans (isBigOAtTop_of_le fun k => ?_) ksA2B_size_isBigOAtTop
  rw [ksA2B_size]
  exact ENat.toNat_le_of_le_natCast (a2bGateComplexity_le_ks k)

open A2BCostAlt

/-- The selected parallel circuit qualifies even at the two forwarding widths. -/
theorem isSecureA2B_fast (k : ℕ) : IsSecureA2B (fast k) := (fast_spec k).1

/-- The selected parallel circuit bounds the gate minimum. -/
theorem a2bGateComplexity_le_fast (k : ℕ) :
    a2bGateComplexity k ≤ ↑(if k ≤ 1 then 0 else gates k : ℕ) :=
  (a2bGateComplexity_le_iff k _).mpr ⟨_, isSecureA2B_fast k, (fast_spec k).2.2.1.le⟩

/-- The circuit that shares products meets the same specification. -/
theorem isSecureA2B_reuse (k : ℕ) : IsSecureA2B (reuse k) := (reuse_spec k).1

/-- Sharing products gives the selected cost at every width above one. -/
theorem a2bGateComplexity_le_reuse (k : ℕ) :
    a2bGateComplexity k ≤ ↑(if k ≤ 1 then 0 else Reuse.gates k : ℕ) :=
  (a2bGateComplexity_le_iff k _).mpr ⟨_, isSecureA2B_reuse k, (reuse_spec k).2.2.1.le⟩

/-- From width three the selected shared-product cost meets both earlier bounds. -/
theorem reuse_le_min {k : ℕ} (hk : 3 ≤ k) :
    Reuse.gates k ≤ min (5 * k + 3) (28 * ksRounds k - 3) := by
  refine (Reuse.gates_le_original k).trans (le_min (linear k (by omega)) ?_)
  by_cases h : k = 3
  · subst k
    decide
  have h₂ : 2 ≤ ksRounds k := by
    by_contra! hr
    have := le_two_pow_ksRounds k
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show ksRounds k ≤ 1 by omega)
    omega
  have hlog : Nat.clog 2 (k - 2) ≤ ksRounds k :=
    (Nat.clog_mono_right 2 (show k - 2 ≤ k - 1 by omega)).trans (le_max_left _ _)
  have := logarithmic k
  omega

/-- Use the four-gate witness at width two and shared products at larger widths. -/
theorem a2bGateComplexity_bounds {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ a2bGateComplexity k ∧ a2bGateComplexity k ≤ ↑(if k = 2 then 4 else Reuse.gates k : ℕ) := by
  refine ⟨three_le_a2bGateComplexity hk, ?_⟩
  split
  · subst k
    exact a2bGateComplexity_two_le
  · simpa only [ite_eq_right (show ¬ k ≤ 1 by omega)] using a2bGateComplexity_le_reuse k

/-- Correctness without arithmetic requires disjoint sets of shifts and AND or OR gates. -/
theorem two_mul_clog_le_size {k : ℕ} (c : A2BCircuit k) (ha : c.countOps arithmetic = 0)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) : 2 * Nat.clog 2 k ≤ c.size := by
  have he : (fun op : WordOp k => !A2BCost.WordOp.IsBitwise op) = arithmetic := by
    funext op
    cases op <;> rfl
  have hs := Nat.clog_le_of_le_pow (shift_lower_bound c ha hc)
  have hb := Nat.clog_le_of_le_pow (le_two_pow_andOrCount c hc (by rw [he, ha]))
  rw [two_mul]
  refine (Nat.add_le_add hs hb).trans ?_
  apply A2BCost.countOps_add_le c.program
  intro op
  cases op <;> simp [shift, A2BCost.WordOp.IsAndOr]

/-- The restricted gate minimum is at least twice the ceiling logarithm.
The unrestricted minimum is also a lower bound, and shared products supply an upper bound. -/
theorem restrictedCost_bounds (k : ℕ) :
    max (a2bGateComplexity k) ↑(2 * Nat.clog 2 k : ℕ) ≤ restrictedCost k ∧
      restrictedCost k ≤ ↑(if k ≤ 1 then 0 else Reuse.gates k : ℕ) := by
  refine ⟨max_le (minCost_mono fun _ h => h.1) (le_minCost_iff.mpr ?_), ?_⟩
  · rintro c ⟨hc, ha⟩
    exact_mod_cast two_mul_clog_le_size c ha hc.2.1
  · rw [← (reuse_spec k).2.2.1]
    exact minCost_le (a := reuse k) ⟨isSecureA2B_reuse k, (reuse_spec k).2.2.2.1⟩

end Masking.Joined
