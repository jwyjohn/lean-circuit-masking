/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustPrefix
public import Masking.Explore.PINIMixed.RegisteredAdder
public import Masking.Explore.PINIMixed.PrefixCosts
public import Masking.Explore.PINIJoined.CompactProof
public import Mathlib.Tactic.IntervalCases

/-!
# Costs of the balanced prefix adder

The network comparison sums the two serial cell depths. The parallel
conversions run at the same time. The compact addition comparison counts
the extra combinational gates separately from register operations.
-/

@[expose] public section

namespace Masking.PINIMixed

open Pipeline Pipeline.Prefix PINIJoined

/-- Cell depth budget for the registered conversion network. -/
def registeredAdderStages (k : ℕ) := latency (robustB2A k) + latency (robustA2B k)

/-- The serial depth budget counts the parallel input conversions once. -/
theorem registeredAdderStages_eq (k : ℕ) :
    registeredAdderStages k = if k ≤ 1 then 2 else 2*k + 1 := by
  rw [registeredAdderStages, (robustB2A_cost k).2.2.1]
  split
  · rename_i h
    rw [(robustA2B_cost_small k h).2.2.1]
  · rename_i h
    rw [(robustA2B_cost k (by omega)).2.2.1]
    omega

/-- Four exact two-share costs. -/
theorem robustKsAdd_two (k : ℕ) :
    (robustKsAdd 2 k).size = 70 * ksRounds k + 8 ∧
    (robustKsAdd 2 k).regCount = 36 * ksRounds k + 4 ∧
    (robustKsAdd 2 k).randCount = 2 * ksRounds k ∧
    (robustKsAdd 2 k).depth regCost = 2 * ksRounds k + 2 := by
  obtain ⟨g,q,w,d⟩ := robustKsAdd_cost 2 k
  rw [g,q,w,d]
  norm_num [addGates,addRegs,addWords,addDepth,gates,regs,Product.pairs]
  constructor <;> ring

/-- At ordinary widths and share counts, separate the extra gates and the tape saving. -/
theorem robustKsAdd_vs_compactAdd (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let j := ksRounds k
    let c := robustKsAdd n k
    c.size = (compactAdd n k).size + c.regCount + j * (3 * n^2 - n) ∧
    c.randCount + j * (n * (n-1) / 2) = (compactAdd n k).randCount := by
  dsimp only
  obtain ⟨cg,cw⟩ := compactAdd_cost n k hn hk
  obtain ⟨g,q,w,_⟩ := robustKsAdd_cost n k
  rw [cg,cw,g,q,w,addWords,Product.pairs]
  constructor
  · rw [addGates,addRegs,gates,regs]
    have hj := one_le_ksRounds k
    generalize ksRounds k = j at *
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have e : 7 * (a+1)^2 - 2*(a+1) = 7*a^2+12*a+5 := by
      rw [show 7 * (a+1)^2 = 7*a^2+12*a+5 + 2*(a+1) by ring, Nat.add_sub_cancel]
    have f : 3 * (a+1)^2 - (a+1) = 3*a^2+5*a+2 := by
      rw [show 3 * (a+1)^2 = 3*a^2+5*a+2 + (a+1) by ring, Nat.add_sub_cancel]
    rw [e,f]
    ring
  · ring

/-- Small parameters use the direct compact circuit. -/
theorem robustKsAdd_vs_compactAdd_small (n k : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (compactAdd n k).size + ((robustKsAdd n k).size - n) = (robustKsAdd n k).size ∧
    (robustKsAdd n k).randCount = (compactAdd n k).randCount + addWords n k := by
  obtain ⟨g,w⟩ := compactAdd_cost_small n k h
  rw [g,w,(robustKsAdd_cost n k).1,(robustKsAdd_cost n k).2.2.1,Nat.zero_add]
  have h' : n ≤ (7 * ksRounds k + 4) * n :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold addGates
  omega

/-- For eight or more prefix rounds the word width exceeds both linear thresholds. -/
theorem width_large_rounds (k j : ℕ) (h : ksRounds k = j) (hj : 8 ≤ j) :
    12 * j + 2 ≤ k := by
  have le : 12 * j ≤ 2^(j-1) := by
    clear h
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-1 = (j-1)+1 by omega,pow_succ]
      omega
  have := (prefix_interval k j).mp h
  omega

/-- Width thresholds for the two-share prefix circuit and the serial conversion path. -/
theorem robustKsAdd_vs_registeredAdder (k : ℕ) :
    let c := robustKsAdd 2 k
    let a := registeredAdderCost k
    (c.size < a.1 ↔ (30 ≤ k ∧ k ≤ 33) ∨ 37 ≤ k) ∧
    (c.regCount < a.2.1 ↔ 84 ≤ k) ∧
    (c.randCount < a.2.2 ↔ k ≤ 9) ∧
    (c.depth regCost < registeredAdderStages k ↔ 2 ≤ k) := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustKsAdd_two k
  rw [g,q,w,d,registeredAdder_cost,registeredAdderStages_eq]
  generalize h : ksRounds k = j
  have hj := (prefix_interval k j).mp h
  by_cases hj' : 8 ≤ j
  · have := width_large_rounds k j h hj'
    rw [ite_eq_right (show ¬k ≤ 1 by omega), ite_eq_right (show ¬k ≤ 1 by omega)]
    dsimp only
    omega
  interval_cases j <;> norm_num at hj <;> split <;> dsimp only <;> omega

end Masking.PINIMixed
