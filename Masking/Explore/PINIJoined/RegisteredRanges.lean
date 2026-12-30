/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.RegisteredTrees
public import Masking.Explore.PINIJoined.TreeGates
public import Masking.Explore.PINIMixed.PairStage
public import Masking.Explore.PINIMixed.JointMin
public import Masking.Explore.PINIMixed.FourMessage

/-!
# Register count and depth intervals

The competing circuits have explicit register marks. Each resource
has its own attaining circuit.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed RegisterCover

variable {n k t : ℕ}

/-- Costs of correctly marked programs in the robust model. -/
def regCosts (n k t : ℕ) (I O : Encoding n (BitVec k))
    (f : RegisteredConversion n k → ℕ) : Set ℕ :=
  {w | ∃ c : RegisteredConversion n k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
    Implements (gadget c) I O (fun s => s) ∧ IsRobustPINI (gadget c) c.glitchExt t ∧ f c = w}

/-- Two-share and width-two witnesses precede the general A2B trees. -/
def bestRegsA (n k : ℕ) :=
  if n = 2 then (if k ≤ 3 then 2 else min (3*k) (36*ksRounds k))
  else if k = 2 then n*(n-1) else min (intervalRegs n k) (csaRegs n k)

/-- Two-share and width-two witnesses precede the general B2A trees. -/
def bestRegsB (n k : ℕ) :=
  if n = 2 then (if k ≤ 4 then 2 else 3)
  else if k = 2 then n*(n-1) else min (intervalMaskRegs n k) (csaMaskRegs n k)

/-- Depth one suffices for two shares or two bits. -/
def bestDepthA (n k : ℕ) :=
  if n = 2 ∨ k = 2 then 1 else min (treeDepth n k) (csaDepth n k)

/-- B2A uses the same two special cases. -/
def bestDepthB (n k : ℕ) :=
  if n = 2 ∨ k = 2 then 1 else min (maskDepth n k) (csaMaskDepth n k)

private theorem smallRegs (hk : 2 ≤ k) (ht : 1 ≤ t) :
    bestRegsA 2 k ∈ regCosts 2 k t (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (·.regCount) ∧
    bestRegsB 2 k ∈ regCosts 2 k t (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (·.regCount) := by
  simp only [bestRegsA,bestRegsB,ite_true]
  by_cases h : k ≤ 3
  · rw [ite_eq_left h,ite_eq_left (by omega : k ≤ 4)]
    have a := (isLeast_regCount_isRobustPINI_a2b k t h ht).1
    have b := (isLeast_regCount_isRobustPINI_b2a k t h ht).1
    rw [ite_eq_right (by omega : ¬ k ≤ 1)] at a b
    exact ⟨a,b⟩
  rw [ite_eq_right h]
  refine ⟨regCount_mem_a2b k t hk,?_⟩
  split
  · rw [show k = 4 by omega]
    exact (isLeast_regCount_isRobustPINI_b2a_four t ht).1
  exact ⟨_,(robustB2A_valid k).1,rfl,robustB2A_implements k,robustB2A_isRobustPINI k t,
    (robustB2A_cost k).2.1⟩

private theorem best_mem (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    let a := regCosts n k t (addEncoding n (BitVec k)) (xorEncoding n k)
    let b := regCosts n k t (xorEncoding n k) (addEncoding n (BitVec k))
    bestRegsA n k ∈ a (·.regCount) ∧ bestRegsB n k ∈ b (·.regCount) ∧
    bestDepthA n k ∈ a (·.depth regCost) ∧ bestDepthB n k ∈ b (·.depth regCost) := by
  by_cases e : n = 2
  · subst n
    have a := (isLeast_latency_isRobustPINI_a2b k t ht).1
    have b := (isLeast_latency_isRobustPINI_b2a k t ht).1
    rw [ite_eq_right (by omega : ¬ k ≤ 1)] at a b
    exact ⟨(smallRegs hk ht).1,(smallRegs hk ht).2,a,b⟩
  simp only [bestRegsA,bestRegsB,bestDepthA,bestDepthB,e,false_or,ite_false]
  split
  next h =>
    subst k
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨b,a⟩ := pairTwo_implements m
    exact ⟨⟨_,(pairTwo_valid m).1,pairTwo_marks m,a,pairTwo_isRobustPINI m t,
      (pairTwo_cost m).2.1⟩,⟨_,(pairTwo_valid m).1,pairTwo_marks m,b,
      pairTwo_isRobustPINI m t,(pairTwo_cost m).2.1⟩,
      (pairTwo_minima m t ht).2.1,(pairTwo_minima m t ht).1.1⟩
  have d := (robustRecB2A_cost n k).2.2.2
  rw [ite_eq_right (by omega : n ≠ 0)] at d
  refine ⟨min_mem_cost ?_ ?_,min_mem_cost ?_ ?_,min_mem_cost ?_ ?_,min_mem_cost ?_ ?_⟩
  · exact ⟨_,(robustRecA2B_valid n k).1,robustRecA2B_marks n k,robustRecA2B_implements n k,
      robustRecA2B_isRobustPINI n k t,(robustRecA2B_cost n k).2.1⟩
  · exact ⟨_,(robustCsaA2B_valid n k).1,robustCsaA2B_marks n k,robustCsaA2B_implements n k,
      robustCsaA2B_isRobustPINI n k t,(robustCsaA2B_cost n k).2.1⟩
  · exact ⟨_,(robustRecB2A_valid n k).1,robustRecB2A_marks n k,robustRecB2A_implements n k,
      robustRecB2A_isRobustPINI n k t,(robustRecB2A_cost n k).2.1⟩
  · exact ⟨_,(robustCsaB2A_valid n k).1,robustCsaB2A_marks n k,robustCsaB2A_implements n k,
      robustCsaB2A_isRobustPINI n k t,(robustCsaB2A_cost n k).2.1⟩
  · exact ⟨_,(robustRecA2B_valid n k).1,robustRecA2B_marks n k,robustRecA2B_implements n k,
      robustRecA2B_isRobustPINI n k t,(robustRecA2B_cost n k).2.2.2⟩
  · exact ⟨_,(robustCsaA2B_valid n k).1,robustCsaA2B_marks n k,robustCsaA2B_implements n k,
      robustCsaA2B_isRobustPINI n k t,(robustCsaA2B_cost n k).2.2.2⟩
  · exact ⟨_,(robustRecB2A_valid n k).1,robustRecB2A_marks n k,robustRecB2A_implements n k,
      robustRecB2A_isRobustPINI n k t,d⟩
  exact ⟨_,(robustCsaB2A_valid n k).1,robustCsaB2A_marks n k,robustCsaB2A_implements n k,
    robustCsaB2A_isRobustPINI n k t,(robustCsaB2A_cost n k).2.2.2⟩

/-- Least register counts and depths at every positive order.
The endpoint ratios are the counts divided by n and the depths themselves. -/
theorem register_ranges (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    let a := regCosts n k t (addEncoding n (BitVec k)) (xorEncoding n k)
    let b := regCosts n k t (xorEncoding n k) (addEncoding n (BitVec k))
    CostRange (a (·.regCount)) n (bestRegsA n k) ∧
    CostRange (b (·.regCount)) n (bestRegsB n k) ∧
    CostRange (a (·.depth regCost)) 1 (bestDepthA n k) ∧
    CostRange (b (·.depth regCost)) 1 (bestDepthB n k) := by
  obtain ⟨a,b,c,d⟩ := best_mem hn hk ht
  refine ⟨CostRange.of_mem a ?_,CostRange.of_mem b ?_,CostRange.of_mem c ?_,CostRange.of_mem d ?_⟩
  all_goals rintro _ ⟨v,_,hm,hi,hp,rfl⟩
  · exact le_regCount_of_isRobustPINI_a2b v hm hn hk ht hi hp
  · exact le_regCount_of_isRobustPINI_b2a v hm hn hk ht hi hp
  · exact one_le_depth_of_isRobustPINI v hm hn hk ht (.inr hi) hp
  exact one_le_depth_of_isRobustPINI v hm hn hk ht (.inl hi) hp

end Masking.PINIJoined
