/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustCsaB2A
public import Masking.Explore.PINIMixed.IntervalDirect

/-!
# Cost of carry-save mask addition

Replacing the second prefix addition with one compressor also shortens
the delay lines on the Boolean inputs and the negative masks.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open Product (pairs)
open PINIConv.Rec (Bounds)

namespace Pipeline.CSA

/-- For at least two shares the compressor costs less than the second adder. -/
theorem extra_lt (n k : ℕ) (hn : 2 ≤ n) :
    extraG n < n*treeDepth n k + addGates n k ∧
    extraR n < n*treeDepth n k + addRegs n k ∧ pairs n < addWords n k ∧
    csaMaskDepth n k < maskDepth n k := by
  have d := depth_le n k
  rw [csaDepth,ite_eq_left hn] at d
  have dl := Nat.mul_le_mul_left n (show levels n ≤ treeDepth n k by omega)
  have hj := one_le_ksRounds k
  have hg := Nat.mul_le_mul_right (gates n) (show 2 ≤ 2*ksRounds k by omega)
  have hr := Nat.mul_le_mul_right (regs n) (show 2 ≤ 2*ksRounds k by omega)
  have hw := Nat.mul_le_mul_right (pairs n) (show 2 ≤ 2*ksRounds k by omega)
  have sg := Nat.mul_le_mul_right n (show 11 ≤ 7*ksRounds k+4 by omega)
  have sr := Nat.mul_le_mul_right n (show 6 ≤ 4*ksRounds k+2 by omega)
  have a : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  have b : 2*pairs n+n = n^2 := PINIConv.Rec.pairs n
  have h : 4 ≤ addDepth k := by unfold addDepth; omega
  rw [extraG,extraR,addGates,addRegs,addWords,csaMaskDepth,ite_eq_left hn,
    csaDepth,ite_eq_left hn,maskDepth]
  omega

/-- Any common bound for the inner A2B costs transfers to the mask conversion. -/
theorem transfer (n k : ℕ) (hn : 2 ≤ n) (g q w : ℕ)
    (hg : csaGates n k ≤ g) (hq : csaRegs n k ≤ q) (hw : csaWords n k ≤ w) :
    csaMaskGates n k < n+(n-1)+(n*treeDepth n k + g + addGates n k) +
      (n*n+(n-1)) + (n-1)*(1+maskDepth n k) ∧
    csaMaskRegs n k < n*treeDepth n k + q + addRegs n k + n + (n-1)*maskDepth n k ∧
    csaMaskWords n k < (n-1) + (w + addWords n k + pairs n) := by
  obtain ⟨x,y,z,d⟩ := extra_lt n k hn
  have a := Nat.mul_le_mul_left (n-1) d.le
  have b := Nat.mul_le_mul_left (n-1) (Nat.add_le_add_left d.le 1)
  simp only [csaMaskGates,csaMaskRegs,csaMaskWords,ite_eq_left hn]
  omega

/-- Resource bounds at the exact round count. -/
theorem maskBounds :
    Bounds (fun n k => (robustCsaB2A n k).size) 144 ∧
    Bounds (fun n k => (robustCsaB2A n k).regCount) 79 ∧
    Bounds (fun n k => (robustCsaB2A n k).randCount) 8 := by
  have upper (n k : ℕ) (hn : 2 ≤ n) :
      csaMaskGates n k ≤ 144*ksRounds k*n^2 ∧ csaMaskRegs n k ≤ 79*ksRounds k*n^2 ∧
      csaMaskWords n k ≤ 8*ksRounds k*n^2 := by
    obtain ⟨g,q,w,_⟩ := robustCsaA2B_cost n k
    obtain ⟨G,Q,W,_⟩ := robustRecB2A_cost n k
    have h := Interval.maskUpper n k
    have ha := bounds.1.upper n k
    have hb := bounds.2.1.upper n k
    have hc := bounds.2.2.upper n k
    have t := transfer n k hn _ _ _ (le_refl _) (le_refl _) (le_refl _)
    simp only [G,Q,W,intervalMaskGates,intervalMaskRegs,intervalMaskWords,g,q,w,Nat.mul_assoc]
      at h ha hb hc ⊢
    omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intro n k
    obtain ⟨g,q,w,_⟩ := robustCsaB2A_cost n k
    simp only [g,q,w]
    by_cases hn : 2 ≤ n
    · have u := upper n k hn
      have h := add_bounds n k hn
      simp only [csaMaskGates,csaMaskRegs,csaMaskWords,csaGates,csaRegs,csaWords,
        ite_eq_left hn] at u ⊢
      omega
    · simp [hn,csaMaskGates,csaMaskRegs,csaMaskWords]

end Pipeline.CSA

/-- Quadratic upper bounds for B2A, including all mask handling. -/
theorem robustCsaB2A_le (n k : ℕ) :
    let c := robustCsaB2A n k
    c.size ≤ 144*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 79*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 8*n^2*(Nat.clog 2 k+1) :=
  ⟨CSA.maskBounds.1.le n k,CSA.maskBounds.2.1.le n k,CSA.maskBounds.2.2.le n k⟩

/-- All three B2A counts grow quadratically at fixed width. -/
theorem robustCsaB2A_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (robustCsaB2A n k).size) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustCsaB2A n k).regCount) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustCsaB2A n k).randCount) (fun n => n^2) :=
  ⟨CSA.maskBounds.1.quadratic k,CSA.maskBounds.2.1.quadratic k,CSA.maskBounds.2.2.quadratic k⟩

/-- Strict B2A savings against the registered tree that uses all indices at each node. -/
theorem robustCsaB2A_vs_robustKsB2A (n k : ℕ) :
    let a := robustCsaB2A n k
    let b := robustKsB2A n k
    (a.size < b.size ↔ 1 ≤ n) ∧ (a.regCount < b.regCount ↔ 1 ≤ n) ∧
    (a.randCount < b.randCount ↔ 2 ≤ n) ∧ (a.depth regCost < b.depth regCost ↔ 1 ≤ n) := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustCsaB2A_cost n k
  obtain ⟨G,Q,W,D⟩ := robustKsB2A_cost n k
  rw [g,q,w,d,G,Q,W,D]
  by_cases hn : 2 ≤ n
  · have h : csaGates n k ≤ treeGates n k ∧ csaRegs n k ≤ treeRegs n k ∧
        csaWords n k ≤ treeWords n k := by
      by_cases h3 : 3 ≤ n
      · have := CSA.full n k
        omega
      rw [show n = 2 by omega]
      norm_num [csaGates,csaRegs,csaWords,treeGates,treeRegs,treeWords,Tree.count,
        PINIConv.Rec.treeSum_split _ (by decide : 2 ≤ 2),
        PINIConv.Rec.treeSum_leaf _ (by decide : 1 < 2),CSA.gateStep,CSA.regStep,CSA.wordStep,
        show Nat.clog 2 2 = 1 by decide]
    have t := CSA.transfer n k hn _ _ _ h.1 h.2.1 h.2.2
    have e := (CSA.extra_lt n k hn).2.2.2
    rw [maskGates,maskRegs,maskWords,ite_eq_right (by omega : n ≠ 0)]
    omega
  interval_cases n <;> simp [maskGates,maskRegs,maskWords,maskDepth,csaMaskGates,
    csaMaskRegs,csaMaskWords,csaMaskDepth,treeWords,addWords,pairs,treeGates,treeRegs,
    Tree.count,addGates,addRegs,gates,regs]

end Masking.PINIMixed
