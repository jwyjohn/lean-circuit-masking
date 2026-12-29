/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Direct

/-!
# Costs of addition on Boolean sharings

Compare a single refresh with a conversion of each operand to arithmetic
shares, a share-wise sum and a conversion back to Boolean shares.
The comparison includes the constant gates in all three conversions.
-/

@[expose] public section

namespace Masking.PINIJoined

/-- Counts for the circuit with a full refresh, including width zero. -/
theorem refreshedAdd_cost (n k : ℕ) :
    (refreshedAdd n k).size = n * (n - 1) + (secAddGates n k + 1) ∧
    (refreshedAdd n k).randCount = n * (n - 1) / 2 + secAddRand n k := by
  change (fullRefresh n k).size + (secAdd n k).size = _ ∧ _
  rw [fullRefresh_size, secAdd_size]
  exact ⟨rfl,rfl⟩

/-- At positive width, `refreshedAdd` uses the carry circuit and one full refresh. -/
theorem refreshedAdd_cost_pos (n k : ℕ) (hk : 1 ≤ k) :
    (refreshedAdd n k).size = n * (n - 1) + 3 * n ^ 2 * k + 1 ∧
    (refreshedAdd n k).randCount = (k + 1) * (n * (n - 1) / 2) := by
  rw [(refreshedAdd_cost n k).1, (refreshedAdd_cost n k).2, secAddGates_eq n k hk,
    secAddRand_eq n k hk, Nat.succ_mul k]
  omega

/-- At positive width the budget for one refresh per multiplication equals
the single refresh budget plus the cost of `k - 1` refreshes. -/
theorem refresh_budget (n k : ℕ) (hk : 1 ≤ k) :
    (secAdd n k).size + k * (fullRefresh n k).size =
      (refreshedAdd n k).size + (k - 1) * (n * (n - 1)) ∧
    (secAdd n k).randCount + k * (fullRefresh n k).randCount =
      (refreshedAdd n k).randCount + (k - 1) * (n * (n - 1) / 2) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [secAdd_size, secAdd_randCount, fullRefresh_size,
    show (fullRefresh n (l + 1)).randCount = n * (n - 1) / 2 from rfl,
    (refreshedAdd_cost n (l + 1)).1, (refreshedAdd_cost n (l + 1)).2,
    Nat.add_sub_cancel, Nat.succ_mul, Nat.succ_mul]
  omega

/-- Small widths or small sharings use one gate per share and no random words. -/
theorem piniAdd_cost_small (n k : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (piniAdd n k).size = n ∧ (piniAdd n k).randCount = 0 := by
  unfold piniAdd
  split
  · exact ⟨xorGadget_size n k,rfl⟩
  split
  · exact ⟨addGadget_size n k,rfl⟩
  omega

/-- Exact counts when both the width and the share count are at least two. -/
theorem piniAdd_cost (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (piniAdd n k).size = n * (n - 1) + 3 * n ^ 2 * k + 1 ∧
    (piniAdd n k).randCount = (k + 1) * (n * (n - 1) / 2) := by
  rw [show piniAdd n k = refreshedAdd n k by simp [piniAdd, show ¬k ≤ 1 by omega,
    show ¬n ≤ 1 by omega]]
  exact refreshedAdd_cost_pos n k (by omega)

/-- For two or more shares and bits, the final conversion alone covers
the direct adder's gates and uses strictly more random words. -/
theorem piniAdd_vs_cgv (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (piniAdd n k).size ≤ (cgvA2B n k).size ∧
    (piniAdd n k).randCount < (cgvA2B n k).randCount := by
  obtain ⟨hg,hr⟩ := piniAdd_cost n k hn hk
  have hp : 0 < n - 1 := by omega
  have hu (a : ℕ) : a ≤ (n - 1) * a := Nat.le_mul_of_pos_left _ hp
  rw [hg, hr, cgvA2B_size, cgvA2B_randCount, cgvA2BGates_eq n k (by omega),
    cgvA2BRand_eq n k (by omega), Nat.mul_add, Nat.mul_add, Nat.succ_mul k]
  constructor
  · have hw : n * (n - 1) ≤ (n - 1) * (2 * n) := by
      rw [Nat.mul_comm n (n - 1)]
      exact Nat.mul_le_mul_left _ (by omega)
    have := hu (3 * n ^ 2 * k)
    omega
  · have hw : n * (n - 1) / 2 < (n - 1) * n := by
      rw [Nat.mul_comm (n - 1) n]
      have := Nat.mul_pos (show 0 < n by omega) hp
      omega
    have := hu (k * (n * (n - 1) / 2))
    omega

/-- Compare with the gate and random word counts of the conversion network.
The random counts coincide exactly for zero or one share. -/
theorem piniAdd_vs_conversion (n k g r : ℕ)
    (hg : g = 2 * (coronGates n + 1) + n + (cgvA2BGates n k + 1))
    (hr : r = 2 * coronRand n + cgvA2BRand n k) :
    (piniAdd n k).size < g ∧ (piniAdd n k).randCount ≤ r ∧
      ((piniAdd n k).randCount < r ↔ 2 ≤ n) := by
  subst g r
  by_cases hn : 2 ≤ n
  · by_cases hk : 2 ≤ k
    · obtain ⟨h₁,h₂⟩ := piniAdd_vs_cgv n k hn hk
      rw [cgvA2B_size] at h₁
      rw [cgvA2B_randCount] at h₂
      omega
    · obtain ⟨h₁,h₂⟩ := piniAdd_cost_small n k (.inl (by omega))
      unfold cgvA2BRand
      omega
  · obtain ⟨h₁,h₂⟩ := piniAdd_cost_small n k (.inr (by omega))
    rw [h₁,h₂]
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;>
      simp [coronRand, cgvA2BRand]
    omega

/-- The comparison applies to any circuit with the costs of two Coron
conversions, one share-wise addition and one CGV conversion. -/
theorem piniAdd_vs_circuit {n k : ℕ}
    (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (hg : c.size = 2 * (coronB2A n k).size + n + (cgvA2B n k).size)
    (hr : c.randCount = 2 * (coronB2A n k).randCount + (cgvA2B n k).randCount) :
    (piniAdd n k).size < c.size ∧ (piniAdd n k).randCount ≤ c.randCount ∧
      ((piniAdd n k).randCount < c.randCount ↔ 2 ≤ n) :=
  piniAdd_vs_conversion n k _ _
    (by rw [hg, coronB2A_size, cgvA2B_size]) (by rw [hr, coronB2A_randCount, cgvA2B_randCount])

end Masking.PINIJoined
