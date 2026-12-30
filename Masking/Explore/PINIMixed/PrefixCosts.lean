/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Joined

/-!
# Exact width conditions for addition through a prefix conversion

The output conversion has constant cost on each interval with a fixed
number of prefix rounds. The first interval covers widths zero through
three. For `n,k ≥ 2` the direct carry adder grows linearly in the width.
-/

@[expose] public section

namespace Masking.PINIMixed

open PINIConv PINIJoined

variable {n k : ℕ}

/-- The two independent cost comparisons for any conversion pair.
At small widths and share counts the direct adder uses just one gate per share. -/
theorem convAdder_lt_carryAdd_iff (B A : Conv n k) :
    ((convAdder B A).gates < (carryAdd n k).size ↔
      2 ≤ n ∧ 2 ≤ k ∧ (2 * B.gates + n + A.gates + 2 * n ^ 2) / (3 * n ^ 2) < k) ∧
    ((convAdder B A).rands < (carryAdd n k).randCount ↔
      2 ≤ n ∧ 2 ≤ k ∧ (2 * B.rands + A.rands) / (n * (n - 1) / 2) < k) := by
  rw [convAdder_gates, convAdder_rands]
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · obtain ⟨hg,hw⟩ := carryAdd_cost_small n k h
    omega
  have hn : 2 ≤ n := by omega
  have hk : 2 ≤ k := by omega
  obtain ⟨hg,hw⟩ := carryAdd_cost n k hn hk
  have hq : 0 < n * (n - 1) / 2 := by
    have h₂ : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have eq : k * (3 * n ^ 2) = 3 * n ^ 2 * (k - 1) + 3 * n ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_comm]
  rw [hg, hw, Nat.div_lt_iff_lt_mul (show 0 < 3 * n ^ 2 by positivity),
    Nat.div_lt_iff_lt_mul hq, eq]
  omega

/-- BCZ costs fewer gates exactly from three shares. -/
theorem bczGates_lt_coronGates_iff (n : ℕ) : bczGates n < coronGates n ↔ 3 ≤ n := by
  match n with
  | 0 | 1 | 2 => decide
  | m + 3 =>
    refine iff_of_true ?_ (by omega)
    induction m with
    | zero => decide
    | succ m ih =>
      rw [bczGates, coronGates]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega

/-- Use Coron through two shares and BCZ from three shares. -/
def prefixB (n k : ℕ) : ConvCircuit n k :=
  if 3 ≤ n then bczB2A n k else coronB2A n k

/-- The input conversion attains both minima over Coron and BCZ.
The two circuits have equal word counts through two shares. -/
theorem prefixB_cell (n k : ℕ) :
    Conv.Valid (prefixB n k) Conv.IsB2A (min (bczGates n) (coronGates n) + 1) (bczRand n) := by
  have hg := bczGates_lt_coronGates_iff n
  unfold prefixB
  split
  · rw [min_eq_left (by omega)]
    exact bczB2A_cell n k
  · have hw : bczRand n = coronRand n := by
      rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl <;> rfl
    rw [min_eq_right (by omega), hw]
    exact coronB2A_cell n k

/-- The selected conversion with the prefix A2B. -/
abbrev prefixAdder (n k : ℕ) :=
  convAdder (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (ksCgvA2B n k))

/-- BCZ uses at most as many random words as Coron for every share count. -/
theorem bczRand_le_coronRand_all (n : ℕ) : bczRand n ≤ coronRand n := by
  by_cases hn : 2 ≤ n
  · exact bczRand_le_coronRand n hn
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> decide

/-- The choice of B2A minimizes both network costs for the fixed prefix A2B. -/
theorem prefixAdder_minima (n k : ℕ) :
    let A := Conv.ofCircuit (ksCgvA2B n k)
    let D := convAdder (Conv.bcz n k) A
    let E := convAdder (Conv.coron n k) A
    (prefixAdder n k).gates = min D.gates E.gates ∧
    (prefixAdder n k).rands = min D.rands E.rands := by
  have hw : bczRand n ≤ coronRand n := by
    by_cases hn : 2 ≤ n
    · exact bczRand_le_coronRand n hn
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> decide
  have hg : (prefixB n k).size = min (bczGates n) (coronGates n) + 1 := (prefixB_cell n k).gates
  have hr : (prefixB n k).randCount = bczRand n := (prefixB_cell n k).rands
  simp only [prefixAdder, convAdder_gates, convAdder_rands, hg, hr, bczB2A_size,
    bczB2A_randCount, coronB2A_size, coronB2A_randCount]
  omega

/-- Gate count of the minimizing path with `j` prefix rounds. -/
def prefixGates (n j : ℕ) : ℕ :=
  2 * (min (bczGates n) (coronGates n) + 1) + n +
    ((n - 1) * (6 * n ^ 2 + 3 * n + 1 + (j - 1) * (9 * n ^ 2 - 3 * n)) + 1)

/-- Random word count of the same path with `j` prefix rounds. -/
def prefixWords (n j : ℕ) : ℕ :=
  2 * bczRand n + (n - 1) * (n + (3 * j - 1) * (n * (n - 1) / 2))

/-- Changing the width within a prefix interval leaves both counts unchanged. -/
theorem prefixAdder_cost (n k : ℕ) :
    (prefixAdder n k).gates = prefixGates n (ksRounds k) ∧
    (prefixAdder n k).rands = prefixWords n (ksRounds k) := by
  rw [convAdder_gates, convAdder_rands, (prefixB_cell n k).gates, (prefixB_cell n k).rands,
    Conv.ofCircuit_gates, Conv.ofCircuit_rands, ksCgvA2B_size_eq, ksCgvA2B_randCount_eq]
  exact ⟨rfl,rfl⟩

/-- The prefix path gives a circuit with the indicated counts and input privacy. -/
theorem prefixAdder_use (n k : ℕ) :
    ConversionUse (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (ksCgvA2B n k))
      (prefixGates n (ksRounds k)) (prefixWords n (ksRounds k)) := by
  rw [← (prefixAdder_cost n k).1, ← (prefixAdder_cost n k).2, convAdder_gates, convAdder_rands,
    (prefixB_cell n k).gates, (prefixB_cell n k).rands, (ksCgvA2B_cell n k).gates,
    (ksCgvA2B_cell n k).rands]
  exact conversionUse (prefixB_cell n k) (ksCgvA2B_cell n k)

/-- The integer widths in the interval with `j` rounds. -/
theorem prefix_interval (k j : ℕ) :
    ksRounds k = j ↔ 1 ≤ j ∧ (j = 1 ∨ 2 ^ (j - 1) + 1 < k) ∧ k ≤ 2 ^ j + 1 := by
  have hu := Nat.clog_le_iff_le_pow (b := 2) (x := k - 1) (y := j) (by decide)
  have hl := Nat.lt_clog_iff_pow_lt (b := 2) (x := k - 1) (y := j - 1) (by decide)
  have := Nat.zero_le (2 ^ (j - 1))
  unfold ksRounds
  omega

/-- Exact width thresholds on each interval of `prefix_interval`.
The gate and word comparisons use the same minimizing input conversion. -/
theorem prefixAdder_vs_carryAdd (n k j : ℕ) (hj : ksRounds k = j) :
    ((prefixAdder n k).gates < (carryAdd n k).size ↔
      2 ≤ n ∧ 2 ≤ k ∧ (prefixGates n j + 2 * n ^ 2) / (3 * n ^ 2) < k) ∧
    ((prefixAdder n k).rands < (carryAdd n k).randCount ↔
      2 ≤ n ∧ 2 ≤ k ∧ prefixWords n j / (n * (n - 1) / 2) < k) := by
  subst j
  rw [← (prefixAdder_cost n k).1, ← (prefixAdder_cost n k).2]
  have h := convAdder_lt_carryAdd_iff (Conv.ofCircuit (prefixB n k))
    (Conv.ofCircuit (ksCgvA2B n k))
  rw [← convAdder_gates, ← convAdder_rands] at h
  exact h

end Masking.PINIMixed
