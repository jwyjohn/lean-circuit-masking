/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredReverse
public import Masking.Explore.PINIConv.RecB2ACost

/-!
# Cost of the registered conversion to arithmetic residues

The two projections cost two gates per share in either model. Compare
the remaining interval conversion with the ordinary balanced conversion.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIConv PINIMixed PINIMixed.Pipeline Prefix

/-- The public projection adds one literal and one AND per share. -/
theorem robustB2AQ_cost (n k q : ℕ) :
    let c := robustB2AQ n k q
    c.size = intervalMaskGates n k + 2*n ∧ c.regCount = intervalMaskRegs n k ∧
    c.randCount = intervalMaskWords n k ∧
    c.depth regCost = if n = 0 then 0 else maskDepth n k := by
  rw [robustB2AQ, Stage.indexedCircuit_eq]
  obtain ⟨g,r,w,d⟩ := robustRecB2A_cost n k
  rw [robustRecB2A, Stage.indexedCircuit_eq] at g r w d
  obtain ⟨x,y,z,v⟩ := (MaskedSum.intervalConversion n k).cost_exact
  rw [x] at g
  rw [y] at r
  rw [z] at w
  rw [v] at d
  obtain ⟨a,b,c,e⟩ := (RegReverse.convert n k q).cost_exact
  dsimp only
  rw [a,b,c,e]
  let F := MaskedSum.intervalConversion n k
  change F.g + n*2 = _ ∧ F.q + n*0 = _ ∧ F.r + 0 = _ ∧ (if n = 0 then 0 else F.d+0) = _
  exact ⟨by rw [Nat.mul_comm n,show F.g = _ from g], by simpa using r,w,d⟩

/-- Quadratic bounds in the share count and logarithmic bounds in the width. -/
theorem robustB2AQ_le (n k q : ℕ) :
    let c := robustB2AQ n k q
    c.size ≤ 80*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 47*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 5*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨a,b,c,_⟩ := robustB2AQ_cost n k q
  obtain ⟨g,r,w,_⟩ := robustRecB2A_cost n k
  obtain ⟨x,y,z⟩ := robustRecB2A_le n k
  dsimp only
  rw [a,b,c,← g,← r,← w]
  have h : n ≤ n^2*(Nat.clog 2 k+1) :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_assoc 80]
  rw [Nat.mul_assoc 78] at x
  exact ⟨by omega,y,z⟩

private theorem corePrice (n k : ℕ) (hn : 2 ≤ n) :
    (recB2A n k).size < intervalMaskGates n k ∧
      intervalMaskWords n k < (recB2A n k).randCount := by
  have j := one_le_ksRounds k
  have p : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have l : (ksB2ALayers n + 1)*(n-1) ≤ n*(n-1) :=
    Nat.mul_le_mul_right _ (by unfold ksB2ALayers; split <;> omega)
  have a := (Rec.add_bounds n k hn).2
  have u := (Merge.savings n k).1
  rw [Merge.gates] at u
  have v := Nat.mul_le_mul_left (ksRounds k) (show 9*n^2 ≤ 18*n^2-n by omega)
  rw [Nat.mul_left_comm] at v
  rw [Nat.mul_assoc 9] at a
  obtain ⟨g,_,w,_⟩ := robustRecA2B_cost n k
  have g' := (robustRecA2B_vs_recA2B n k).1.mpr hn
  have w' := (robustRecA2B_overhead n k).2.2.1
  rw [g] at g'
  rw [w] at w'
  have s : Product.pairs n < intervalSaved n k := by
    have hs : n^2 ≤ Interval.squares n := by
      unfold Interval.squares
      rw [Rec.treeSum_split _ hn]
      omega
    have := (Interval.moment_bounds n).2.1
    have h := Nat.mul_le_mul_right (Interval.squares n - Interval.lengths n)
      (show 2 ≤ ksRounds k + 1 by omega)
    have e := Rec.pairs n
    unfold intervalSaved Product.pairs
    omega
  have z : addWords n k ≤ ksAddRand n (ksRounds k) := by
    rw [ksAddRand_eq _ _ j]
    exact Nat.mul_le_mul_right _ (show 2*ksRounds k ≤ 3*ksRounds k-1 by omega)
  have m : n-1 ≤ (ksB2ALayers n+1)*(n-1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [recB2A_size_eq n k hn, recB2A_randCount_eq n k hn,intervalMaskGates,intervalMaskWords]
  omega

/-- Strict comparisons include both directions, the zero-share tie and
the singleton tape tie. The ordinary circuit has no registers. -/
theorem robustB2AQ_vs_b2aQ (n k q : ℕ) :
    let c := robustB2AQ n k q
    let b := b2aQ n k q
    (b.size < c.size ↔ 0 < n) ∧ (c.size < b.size ↔ False) ∧
    (0 < c.regCount ↔ 0 < n) ∧ (0 < c.depth regCost ↔ 0 < n) ∧
    (c.randCount < b.randCount ↔ 2 ≤ n) ∧ (b.randCount < c.randCount ↔ False) := by
  obtain ⟨a,b,c,d⟩ := robustB2AQ_cost n k q
  obtain ⟨x,y⟩ := b2aQ_cost n k q
  dsimp only
  rw [a,b,c,d,x,y,← recB2A_size,← recB2A_randCount]
  by_cases hn : 2 ≤ n
  · obtain ⟨g,w⟩ := corePrice n k hn
    rw [ite_eq_right (by omega : n ≠ 0),intervalMaskRegs,maskDepth]
    simp only [Nat.add_lt_add_iff_right,g,not_lt.mpr g.le,w,not_lt.mpr w.le,hn,
      show 0 < n by omega, iff_true, and_true, true_and]
    omega
  obtain ⟨g,r,w⟩ := Interval.countsB n k
  obtain ⟨g',r',w',_⟩ := robustRecB2A_cost n k
  rw [g'] at g
  rw [r'] at r
  rw [w'] at w
  rw [g,r,w,recB2A_size,recB2A_randCount,recB2AGates,recB2ARand,ite_eq_right hn,ite_eq_right hn]
  interval_cases n <;> simp [show Direct.pairCount 0 = 0 by decide,
    show Direct.pairCount 1 = 0 by decide,show Direct.mass 0 = 0 by decide,
    show Direct.mass 1 = 0 by decide, Product.pairs,Interval.delaysB,Interval.short,maskDepth]

end Masking.PINIModQ
