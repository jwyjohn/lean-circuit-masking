/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustCsaA2B
public import Masking.Explore.PINIMixed.PrefixCosts

/-!
# Bounds and exact depth comparison for the carry-save conversion

At a split the two row pairs differ by at most four stages.
Only the last addition depends on the word width.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open PINIConv.Rec (treeSum treeSum_le Bounds)
namespace Pipeline.CSA

/-- The pair reduction uses at most four stages per level above the leaves. -/
theorem levels_le (n : ℕ) : levels n ≤ 4*(Nat.clog 2 n - 1) := by
  by_cases h : 2 ≤ n
  · have := Nat.clog_mono_right 2 (show (n+2)/3 ≤ n-n/2 by omega)
    unfold levels
    rw [Interval.height h]
    omega
  interval_cases n <;> decide

/-- The two child heights differ by at most one four-stage merge. -/
theorem wait_le (n : ℕ) (h : 4 ≤ n) : wait n ≤ 4*n := by
  have he := levels_split (show 4 ≤ n/2+n/2 by omega)
  rw [show n/2+n/2-(n/2+n/2)/2 = n/2 by omega] at he
  have := levels_mono (show n-n/2 ≤ n/2+n/2 by omega)
  exact (Nat.mul_le_mul (show 2*(n/2) ≤ n by omega)
    (show levels (n-n/2)-levels (n/2) ≤ 4 by omega)).trans (Nat.mul_comm _ _).le

/-- Upper bounds for each local increment, including both delay lines. -/
theorem step_le (n : ℕ) (hn : 2 ≤ n) :
    gateStep n ≤ 23*n^2 ∧ regStep n ≤ 11*n^2 ∧ wordStep n ≤ n^2 := by
  by_cases h : 4 ≤ n
  · have w := wait_le n h
    have p : 2*Product.pairs n + n = n^2 := PINIConv.Rec.pairs n
    have a : 4*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h
    have b : n*(n-1)+n = n^2 := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),pow_two]
    have g : gates n + 4*n = 9*n^2 := by unfold gates; nlinarith
    have r : regs n + n = 4*n^2 := by unfold regs; nlinarith
    simp only [gateStep,regStep,wordStep,ite_eq_right (by omega : n ≠ 2),
      ite_eq_right (by omega : n ≠ 3)]
    omega
  interval_cases n <;> decide

/-- Three width-independent bounds for the reduction alone. -/
theorem reduction_le (n : ℕ) :
    treeSum gateStep n ≤ 46*n^2 ∧ treeSum regStep n ≤ 22*n^2 ∧ treeSum wordStep n ≤ 2*n^2 :=
  ⟨treeSum_le (C := 23) (fun i h => (step_le i h).1) n,
   treeSum_le (C := 11) (fun i h => (step_le i h).2.1) n,
   treeSum_le (C := 1) (fun i h => by simpa using (step_le i h).2.2) n⟩

/-- The final adder supplies the common lower bound for all three resources. -/
theorem add_bounds (n k : ℕ) (hn : 2 ≤ n) :
    let z := ksRounds k*n^2
    17*z ≤ addGates n k ∧ addGates n k ≤ 20*z ∧
    8*z ≤ addRegs n k ∧ addRegs n k ≤ 10*z ∧
    z ≤ 2*addWords n k ∧ addWords n k ≤ z := by
  have hj := one_le_ksRounds k
  have h : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  have h' := Nat.mul_le_mul_left (ksRounds k) h
  have := Nat.le_mul_of_pos_left n hj
  rw [Nat.mul_left_comm] at h'
  obtain ⟨a,b⟩ := Merge.savings n k
  have c := Interval.words_eq k n
  have g : 18*n^2-n+n = 18*n^2 := by omega
  have e := congrArg (ksRounds k * ·) g
  rw [Nat.mul_add,Nat.mul_left_comm (ksRounds k) 18] at e
  rw [Merge.gates] at a
  rw [Merge.regs,Nat.mul_add,Nat.mul_left_comm (ksRounds k) 8,
    Nat.mul_left_comm (ksRounds k) 2] at b
  rw [Merge.words] at c
  dsimp only
  omega

/-- Quadratic growth in the share count, with one logarithmic factor in the width. -/
theorem bounds :
    Bounds (fun n k => (robustCsaA2B n k).size) 66 ∧
    Bounds (fun n k => (robustCsaA2B n k).regCount) 32 ∧
    Bounds (fun n k => (robustCsaA2B n k).randCount) 3 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intro n k
    obtain ⟨g,q,w,_⟩ := robustCsaA2B_cost n k
    simp only [g,q,w,csaGates,csaRegs,csaWords,Nat.mul_assoc]
    by_cases hn : 2 ≤ n
    · have h := add_bounds n k hn
      have := reduction_le n
      have := Nat.le_mul_of_pos_left (n^2) (one_le_ksRounds k)
      rw [ite_eq_left hn]
      omega
    · simp [hn]

/-- The depth never exceeds either earlier tree depth. -/
theorem depth_le (n k : ℕ) : csaDepth n k ≤ treeDepth n k := by
  unfold csaDepth treeDepth
  split
  · rename_i hn
    have p := Nat.clog_pos (b := 2) (by decide) (show 1 < n by omega)
    have h : 4 ≤ addDepth k := by unfold addDepth; have := one_le_ksRounds k; omega
    have e := Nat.mul_le_mul_right (Nat.clog 2 n-1) h
    rw [Nat.mul_sub (addDepth k),Nat.mul_one,Nat.mul_comm (addDepth k)] at e
    have := Nat.le_mul_of_pos_left (addDepth k) p
    have := levels_le n
    omega
  exact Nat.zero_le _

/-- Condition for a strict saving of register stages at a fixed share count and width. -/
def shorter (n k : ℕ) : Prop :=
  3 ≤ n ∧ (4 ≤ k ∨ n ≤ 3*2^(Nat.clog 2 n-2))

/-- A narrow word saves stages exactly when the last merge level is incomplete enough. -/
theorem depth_lt (n k : ℕ) : csaDepth n k < treeDepth n k ↔ shorter n k := by
  by_cases hn : 3 ≤ n
  · have h := Nat.lt_clog_iff_pow_lt (b := 2) (x := n) (y := 1) (by decide)
    have p : 2 ≤ Nat.clog 2 n := by norm_num at h; omega
    have q := Nat.clog_le_iff_le_pow (b := 2) (x := (n+2)/3) (y := Nat.clog 2 n-2) (by decide)
    have j := prefix_interval k 1
    have := one_le_ksRounds k
    rw [csaDepth,ite_eq_left (by omega),treeDepth,shorter]
    by_cases hk : 4 ≤ k
    · have d : 6 ≤ addDepth k := by unfold addDepth; norm_num at j; omega
      have e := Nat.mul_le_mul_right (Nat.clog 2 n-1) d
      rw [Nat.mul_sub (addDepth k),Nat.mul_one,Nat.mul_comm (addDepth k)] at e
      have := levels_le n
      omega
    · have d : addDepth k = 4 := by unfold addDepth; norm_num at j; omega
      rw [d,levels]
      omega
  interval_cases n <;> simp [csaDepth,treeDepth,shorter,
    show Nat.clog 2 2 = 1 by decide,show levels 2 = 0 by decide]

end Pipeline.CSA

/-- A sum of logarithmic terms bounds the register depth. -/
theorem robustCsaA2B_depth_le (n k : ℕ) :
    (robustCsaA2B n k).depth regCost ≤
      4*(Nat.clog 2 n-1) + 2*Nat.clog 2 k + 4 := by
  rw [(robustCsaA2B_cost n k).2.2.2,csaDepth,addDepth,ksRounds]
  have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
  have := CSA.levels_le n
  split <;> omega

/-- The circuit pays a quadratic cost in shares and a logarithmic cost in width. -/
theorem robustCsaA2B_le (n k : ℕ) :
    let c := robustCsaA2B n k
    c.size ≤ 66*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 32*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 3*n^2*(Nat.clog 2 k+1) :=
  ⟨CSA.bounds.1.le n k,CSA.bounds.2.1.le n k,CSA.bounds.2.2.le n k⟩

/-- At fixed width every count grows quadratically with the number of shares. -/
theorem robustCsaA2B_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (robustCsaA2B n k).size) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustCsaA2B n k).regCount) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustCsaA2B n k).randCount) (fun n => n^2) :=
  ⟨CSA.bounds.1.quadratic k,CSA.bounds.2.1.quadratic k,CSA.bounds.2.2.quadratic k⟩

end Masking.PINIMixed
