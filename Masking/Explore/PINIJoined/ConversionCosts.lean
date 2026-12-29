/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.JoinedGates
public import Masking.Explore.PINIJoined.PrefixCells
public import Masking.Explore.PINIMixed.PrefixCosts
public import Masking.Explore.PINIConv.RecChain
public import Masking.Explore.PINIConv.B2ASecurity

/-!
# The cost of the last conversion

At two or more shares the root of the balanced XOR conversion alone
costs more than compact addition. The two children add their own costs.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv

variable {n k : ℕ}

/-- The three output conversions in the comparison for arbitrary share counts. -/
def OutputChoice (A : ConvCircuit n k) : Prop :=
  A = xorRecA2B n k ∨ A = recA2B n k ∨ A = ksCgvA2B n k

/-- The three input conversions that use prefix addition. -/
def PrefixInput (B : ConvCircuit n k) : Prop :=
  B = xorRecB2A n k ∨ B = recB2A n k ∨ B = ksB2A n k

/-- The five input conversions in the comparison for arbitrary share counts. -/
def InputChoice (B : ConvCircuit n k) : Prop :=
  PrefixInput B ∨ B = bczB2A n k ∨ B = coronB2A n k

/-- Every output candidate supplies the circuit and PINI contract. -/
theorem OutputChoice.valid {A : ConvCircuit n k} (h : OutputChoice A) :
    Conv.Valid A Conv.IsA2B A.size A.randCount := by
  rcases h with rfl | rfl | rfl
  · exact ⟨(xorRec_interfaces n k).1, (xorRec_interfaces n k).2.1,
      xorRecA2B_implements n k, xorRecA2B_isPINI n k, rfl, rfl⟩
  · exact ⟨recA2B_wellFormed n k, recA2B_complete n k, recA2B_implements n k,
      recA2B_isPINI n k, rfl, rfl⟩
  · rw [ksCgvA2B_size, ksCgvA2B_randCount]
    exact ksCgvA2B_cell n k

/-- Every input candidate supplies the circuit and PINI contract. -/
theorem InputChoice.valid {B : ConvCircuit n k} (h : InputChoice B) :
    Conv.Valid B Conv.IsB2A B.size B.randCount := by
  rcases h with (rfl | rfl | rfl) | rfl | rfl
  · exact ⟨(xorRec_interfaces n k).2.2.1, (xorRec_interfaces n k).2.2.2,
      xorRecB2A_implements n k, xorRecB2A_isPINI n k, rfl, rfl⟩
  · exact ⟨recB2A_wellFormed n k, recB2A_complete n k, recB2A_implements n k,
      recB2A_isPINI n k, rfl, rfl⟩
  · exact ⟨ksB2A_wellFormed n k, ksB2A_complete n k, ksB2A_implements n k,
      ksB2A_isPINI n k, rfl, rfl⟩
  · rw [bczB2A_size, bczB2A_randCount]
    exact bczB2A_cell n k
  · rw [coronB2A_size, coronB2A_randCount]
    exact coronB2A_cell n k

/-- The XOR variant minimizes both costs among the three output conversions. -/
theorem OutputChoice.minimum {A : ConvCircuit n k} (h : OutputChoice A) :
    (xorRecA2B n k).size ≤ A.size ∧ (xorRecA2B n k).randCount ≤ A.randCount := by
  obtain ⟨hg, hw⟩ := xorRecA2B_savings n k
  rcases h with rfl | rfl | rfl
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨by omega, hw.le⟩
  by_cases hn : n = 2
  · subst n
    rw [(xorRecA2B_two_cost k).1, (xorRecA2B_two_cost k).2, ksCgvA2B_size_eq,
      ksCgvA2B_randCount_eq]
    norm_num
    have := one_le_ksRounds k
    omega
  have := (recA2B_size_lt_ksCgvA2B_iff n k).mpr hn
  refine ⟨by omega, ?_⟩
  rw [hw]
  by_cases h₃ : 3 ≤ n
  · exact ((recA2B_randCount_lt_ksCgvA2B_iff n k).mpr h₃).le
  rw [recA2B_randCount, recA2BRand, Rec.treeSum_leaf _ (by omega)]
  exact Nat.zero_le _

/-- Each XOR merge pays for the compact formula plus one full refresh and one gate. -/
theorem xor_merge_cost (n k : ℕ) :
    (xorRefreshAdder k).nodeGates n =
      7 * n ^ 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) + n * (n - 1) + 1 := by
  have f := (RefreshKS.full_cost n k).1
  rw [ksAddGates_eq] at f
  have e : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; ring
  have step : 9 * n ^ 2 - 3 * n = 7 * n ^ 2 - 2 * n + (2 * n ^ 2 - n) := by omega
  rw [step, Nat.mul_add] at f
  simp only [Rec.Adder.nodeGates, xorRefreshAdder]
  omega

/-- A lower bound from the root alone, including the two expansion refreshes. -/
theorem xorRecA2B_root (hn : 2 ≤ n) (k : ℕ) :
    7 * n ^ 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) + n * (n - 1) + 1 ≤
      (xorRecA2B n k).size ∧
    (3 * ksRounds k + 1) * (n * (n - 1) / 2) ≤ (xorRecA2B n k).randCount := by
  constructor
  · rw [xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1,
      Rec.treeSum_split _ hn, xor_merge_cost]
    exact Nat.le_add_left _ _
  · rw [(xorRecA2B_savings n k).2, recA2B_randCount_split _ _ hn, Rec.words_eq]
    exact Nat.le_add_left _ _

/-- The last conversion alone costs strictly more for two or more shares. -/
theorem compact_lt_output (hn : 2 ≤ n) {A : ConvCircuit n k} (ha : OutputChoice A) :
    (compactAdd n k).size < A.size ∧ (compactAdd n k).randCount < A.randCount := by
  obtain ⟨hg,hw⟩ := xorRecA2B_root hn k
  obtain ⟨ag,aw⟩ := ha.minimum
  have hq := Rec.pairs n
  have hs : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  rw [Nat.succ_mul] at hw
  by_cases hk : 2 ≤ k
  · obtain ⟨dg,dw⟩ := compactAdd_cost n k hn hk
    omega
  obtain ⟨dg,dw⟩ := compactAdd_cost_small n k (.inl (by omega))
  omega

/-- All three input conversions with a prefix loop also exceed direct addition. -/
theorem compact_lt_input (hn : 2 ≤ n) {B : ConvCircuit n k} (hb : PrefixInput B) :
    (compactAdd n k).size < B.size ∧ (compactAdd n k).randCount < B.randCount := by
  have hg : (xorRecA2B n k).size ≤ (xorRecB2A n k).size := by
    rw [xorRecA2B, xorRecB2A, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1,
      (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.1, Rec.Adder.b2aGates, ite_eq_left hn]
    omega
  have hw := recB2A_randCount_eq n k hn
  have h := compact_lt_output hn (A := xorRecA2B n k) (.inl rfl)
  have w := (xorRecA2B_savings n k).2
  obtain ⟨bg,bw⟩ := xorRecB2A_savings n k
  rcases hb with rfl | rfl | rfl
  · omega
  · omega
  obtain ⟨cg,cw⟩ := compact_lt_output hn (A := ksCgvA2B n k) (.inr (.inr rfl))
  rw [ksB2A_size_add, ksB2A_randCount_eq]
  rw [ksCgvA2B_randCount_eq] at cw
  exact ⟨by omega, lt_of_lt_of_le cw (Nat.mul_le_mul_left _ (by omega))⟩

/-- Any input conversion and any of the three outputs give this exact
comparison. At zero or one share the direct costs are `n` and zero. -/
theorem compact_vs_paths (B : Conv n k) {A : ConvCircuit n k} (ha : OutputChoice A) :
    let S := convAdder B (Conv.ofCircuit A)
    (compactAdd n k).size ≤ S.gates ∧ (compactAdd n k).randCount ≤ S.rands ∧
    ((compactAdd n k).size < S.gates ↔ 2 ≤ n ∨ 0 < B.gates ∨ 0 < A.size) ∧
    ((compactAdd n k).randCount < S.rands ↔ 2 ≤ n ∨ 0 < B.rands ∨ 0 < A.randCount) := by
  dsimp only
  rw [convAdder_gates, convAdder_rands, Conv.ofCircuit_gates, Conv.ofCircuit_rands]
  by_cases hn : 2 ≤ n
  · have := compact_lt_output hn ha
    omega
  have := compactAdd_cost_small n k (.inr (by omega))
  omega

end Masking.PINIJoined
