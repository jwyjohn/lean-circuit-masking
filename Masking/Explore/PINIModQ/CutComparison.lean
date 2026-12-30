/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.CsaConversion
public import Masking.Explore.PINIModQ.RegisteredCosts

/-!
# Area and latency of parallel reduction

At a common working width the parallel reduction saves stages from
three shares on. All its thresholds operate at the full share count.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix
open PINIConv.Rec (treeSum treeSum_leaf treeSum_split)

namespace Cuts

private theorem step_bounds (n k : ℕ) (hn : 3 ≤ n) :
    34*ksRounds k*n^2 ≤ stepG n k ∧ 16*ksRounds k*n^2 ≤ stepR n k ∧
    4*ksRounds k*n^2 ≤ 3*RegSum.words n k := by
  have e : stepG n k + 2*ksRounds k*n = (36*ksRounds k+9)*n^2 + 20*n ∧
      stepR n k = (16*ksRounds k+4)*n^2 + (4*ksRounds k+7)*n := by
    cases n with
    | zero => omega
    | succ n =>
      simp only [stepG,stepR,addGates,addRegs,gates,regs,Nat.add_sub_cancel]
      constructor <;> ring
  have u : 3*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  have h := Nat.mul_le_mul_left (ksRounds k) (show n ≤ n^2 by omega)
  have p := PINIConv.Rec.pairs n
  have v := Nat.mul_le_mul_left (ksRounds k) (show n^2 ≤ 3*Product.pairs n by
    unfold Product.pairs; omega)
  rw [Nat.mul_left_comm] at v
  simp only [RegSum.words,Nat.add_mul,Nat.mul_assoc,one_mul] at e ⊢
  omega

private theorem large (n k : ℕ) (hn : 5 ≤ n) :
    intervalQGates n k < count CSA.gateStep (RegSum.size n k) (stepG n k) n ∧
    intervalQRegs n k < count CSA.regStep (RegSum.registers n k) (stepR n k) n ∧
    intervalQWords n k < count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n := by
  have h := RegInterval.upper n k
  have b := step_bounds n k (by omega)
  have u := RegSum.polynomial n k
  have e (c : ℕ) := Nat.mul_le_mul_right c (by omega : 3 ≤ n-2)
  have a := e (stepG n k)
  have r := e (stepR n k)
  have w := e (RegSum.words n k)
  have j := one_le_ksRounds k
  have p : 0 < ksRounds k*n^2 := by positivity
  simp only [count,ite_eq_left (show 2 ≤ n by omega),Nat.add_mul,Nat.mul_assoc] at h b u ⊢
  omega

private theorem few (n k : ℕ) (hn : 2 ≤ n) (hu : n ≤ 4) :
    intervalQGates n k < count CSA.gateStep (RegSum.size n k) (stepG n k) n ∧
    intervalQRegs n k < count CSA.regStep (RegSum.registers n k) (stepR n k) n ∧
    (intervalQWords n k < count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n ↔ 3 ≤ n) ∧
    intervalQWords n k ≤ count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n := by
  have h := one_le_ksRounds k
  interval_cases n <;>
    norm_num [count,intervalQGates,intervalQRegs,intervalQWords,RegInterval.count,
      RegInterval.gateStep,RegInterval.regStep,RegInterval.wordStep,RegInterval.wait,
      treeSum_split _ (by decide : 2 ≤ 4),treeSum_split _ (by decide : 2 ≤ 3),
      treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2),
      show Nat.clog 2 4 = 2 by decide,show Nat.clog 2 3 = 2 by decide,
      show Nat.clog 2 2 = 1 by decide,RegSum.depth,addDepth,
      RegSum.size,RegSum.registers,RegSum.words,stepG,stepR,addGates,addRegs,gates,regs,
      Product.pairs,CSA.gateStep,CSA.regStep,CSA.wordStep,CSA.wait] <;> omega

/-- The depths tie at most at two shares. -/
theorem latency (n k : ℕ) :
    (depth n k < Nat.clog 2 n * RegSum.depth k ↔ 3 ≤ n) ∧
    depth n k ≤ Nat.clog 2 n * RegSum.depth k := by
  by_cases h : 3 ≤ n
  · have v := Nat.lt_clog_iff_pow_lt (b := 2) (x := n) (y := 1) (by decide)
    have e : 2 ≤ Nat.clog 2 n := by norm_num at v; omega
    have j := one_le_ksRounds k
    have m : 10 ≤ RegSum.depth k := by unfold RegSum.depth addDepth; omega
    have u := Nat.mul_le_mul_right (Nat.clog 2 n-1) m
    rw [Nat.mul_sub (RegSum.depth k),Nat.mul_one,Nat.mul_comm (RegSum.depth k)] at u
    have := CSA.levels_le n
    rw [depth,ite_eq_left (by omega)]
    omega
  interval_cases n <;> simp [depth,show CSA.levels 2 = 0 by decide,
    show Nat.clog 2 2 = 1 by decide]

end Cuts

/-- At equal widths, parallel reduction saves depth exactly from three
shares. It spends more gates and registers from two shares and more
random words from three shares. All remaining cases are ties. -/
theorem robustCsaA2BQ_vs_robustRecA2BQ (n k q : ℕ) :
    let a := robustCsaA2BQ n k q
    let b := robustRecA2BQ n k q
    (b.size < a.size ↔ 2 ≤ n) ∧ (b.regCount < a.regCount ↔ 2 ≤ n) ∧
    (b.randCount < a.randCount ↔ 3 ≤ n) ∧
    (a.depth regCost < b.depth regCost ↔ 3 ≤ n) ∧
    b.size ≤ a.size ∧ b.regCount ≤ a.regCount ∧ b.randCount ≤ a.randCount ∧
    a.depth regCost ≤ b.depth regCost := by
  obtain ⟨a,b,c,d⟩ := robustCsaA2BQ_cost n k q
  obtain ⟨e,f,g,i⟩ := robustRecA2BQ_cost n k q
  dsimp only
  rw [a,b,c,d,e,f,g,i]
  have v := Cuts.latency n k
  by_cases hn : 2 ≤ n
  · by_cases hu : n ≤ 4
    · have := Cuts.few n k hn hu
      omega
    have := Cuts.large n k (by omega)
    omega
  obtain ⟨x,y,z⟩ := RegInterval.small n k (by omega)
  rw [x,y,z]
  simp only [Cuts.count,ite_eq_right hn]
  omega

/-- Additive logarithmic bound for the register depth. -/
theorem robustCsaA2BQ_depth_le (n k q : ℕ) :
    (robustCsaA2BQ n k q).depth regCost ≤
      4*(Nat.clog 2 n-1) + 4*Nat.clog 2 k + 10 := by
  rw [(robustCsaA2BQ_cost n k q).2.2.2,Cuts.depth,RegSum.depth,addDepth,ksRounds]
  have := CSA.levels_le n
  have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
  split <;> omega

end Masking.PINIModQ
