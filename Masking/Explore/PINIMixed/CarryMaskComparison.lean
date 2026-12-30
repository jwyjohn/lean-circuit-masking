/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryMaskBounds

/-!
# Exact width thresholds for registered B2A

Cancel the common final adder, recombination, refresh and part of
the output delays. The remaining charge of the carry-save tree is
independent of the width.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix CSA PINIConv.Direct
open PINIConv.Rec (treeSum)

/-- Width-independent coefficient for the additional delays of the interval B2A. -/
def Pipeline.CSA.maskWait (n : ℕ) :=
  2*(Interval.short n + n*Nat.clog 2 n + (n-1)*Nat.clog 2 n)

private theorem charges (n k : ℕ) :
    let j := ksRounds k
    let u := maskWait n
    let v := n*treeDepth n k + (n-1)*treeDepth n k
    intervalGates n k + v = u + j*(36*pairCount n + 17*mass n + u) ∧
    intervalRegs n k + v = u + j*(16*pairCount n + 10*mass n + u) ∧
    intervalWords n k = j*(2*pairCount n) := by
  obtain ⟨g,q,w⟩ := Interval.countsA n k
  obtain ⟨G,Q,W,_⟩ := robustRecA2B_cost n k
  rw [G] at g
  rw [Q] at q
  rw [W] at w
  dsimp only
  rw [g,q,w,maskWait,treeDepth,addDepth]
  exact ⟨by ring,by ring,by ring⟩

private theorem compare_masks (n k : ℕ) (hn : 2 ≤ n) :
    let u := maskWait n
    let v := (n-1)*(levels n + 2)
    (csaMaskGates n k < intervalMaskGates n k ↔
      wins (treeSum gateStep n + extraG n + v) u (36*pairCount n + 17*mass n + u) k) ∧
    (csaMaskRegs n k < intervalMaskRegs n k ↔
      wins (treeSum regStep n + extraR n + v) u (16*pairCount n + 10*mass n + u) k) ∧
    (csaMaskWords n k < intervalMaskWords n k ↔
      wins (treeSum wordStep n + Product.pairs n) 0 (2*pairCount n) k) := by
  dsimp only
  rw [wins_iff,wins_iff,wins_iff]
  have h := charges n k
  have d : csaMaskDepth n k = levels n + 2 + (addDepth k + 1) := by
    rw [csaMaskDepth,ite_eq_left hn,csaDepth,ite_eq_left hn]
    omega
  have e : maskDepth n k = treeDepth n k + (addDepth k + 1) := Nat.add_assoc ..
  simp only [csaMaskGates,csaMaskRegs,csaMaskWords,csaGates,csaRegs,csaWords,
    intervalMaskGates,intervalMaskRegs,intervalMaskWords,ite_eq_left hn,d,e,
    Nat.mul_add (n-1)]
  omega

/-- Exact register, gate and tape thresholds. At one share the new program is a wire. -/
theorem robustCsaB2A_vs_robustRecB2A (n k : ℕ) :
    let a := robustCsaB2A n k
    let b := robustRecB2A n k
    let u := maskWait n
    let v := (n-1)*(levels n + 2)
    (a.size < b.size ↔ n = 1 ∨ 2 ≤ n ∧
      wins (treeSum gateStep n + extraG n + v) u (36*pairCount n + 17*mass n + u) k) ∧
    (a.regCount < b.regCount ↔ n = 1 ∨ 2 ≤ n ∧
      wins (treeSum regStep n + extraR n + v) u (16*pairCount n + 10*mass n + u) k) ∧
    (a.randCount < b.randCount ↔ 2 ≤ n ∧
      wins (treeSum wordStep n + Product.pairs n) 0 (2*pairCount n) k) ∧
    (a.depth regCost < b.depth regCost ↔ 1 ≤ n) := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustCsaB2A_cost n k
  obtain ⟨G,Q,W,D⟩ := robustRecB2A_cost n k
  rw [g,q,w,d,G,Q,W,D]
  by_cases hn : 2 ≤ n
  · obtain ⟨a,b,c⟩ := compare_masks n k hn
    rw [ite_eq_right (by omega : n ≠ 0)]
    simp only [show n ≠ 1 by omega,hn,false_or,true_and]
    exact ⟨a,b,c,iff_of_true (extra_lt n k hn).2.2.2 (by omega)⟩
  interval_cases n <;> simp [csaMaskGates,csaMaskRegs,csaMaskWords,csaMaskDepth,
    intervalMaskGates,intervalMaskRegs,intervalMaskWords,maskDepth,intervalGates,intervalRegs,
    intervalWords,Interval.count,Interval.waitCost,PINIConv.Rec.treeSum_leaf _ (by decide : 0 < 2),
    PINIConv.Rec.treeSum_leaf _ (by decide : 1 < 2),addGates,addRegs,addWords,Product.pairs,
    Prefix.gates,regs]

end Masking.PINIMixed
