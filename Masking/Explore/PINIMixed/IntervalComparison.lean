/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalBounds
public import Masking.Explore.PINIConv.RefreshConversions

/-!
# Costs relative to the full tree and the SNI conversions

The registered programs have the same depth. For the two SNI comparisons,
separate the registers from the extra combinational gates.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix Interval PINIConv

private theorem large (n k : ℕ) (hn : 4 ≤ n) :
    let c := robustRecA2B n k
    c.size < treeGates n k ∧ c.regCount < treeRegs n k ∧ c.randCount < treeWords n k := by
  have hn' : 4*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  have hj := one_le_ksRounds k
  obtain ⟨hg,hq⟩ := Merge.savings n k
  have hw := words_eq k n
  unfold Merge.gates at hg
  unfold Merge.regs at hq
  unfold Merge.words at hw
  have ga := Nat.mul_le_mul_left (ksRounds k) (show 17*n^2 ≤ 18*n^2-n by omega)
  have gb := Nat.mul_le_mul_left (ksRounds k) (show 8*n^2 ≤ 8*n^2+2*n by omega)
  have gw := Nat.mul_lt_mul_of_pos_left (show 2*n^2 + 3*n < 3*n^2 by omega) hj
  have hp : 0 < ksRounds k * n^2 := by positivity
  rw [Nat.mul_left_comm] at ga gb
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (ksRounds k) 3,
    Nat.mul_left_comm (ksRounds k) 3] at gw
  have x := Nat.mul_le_mul_right (addGates n k) (show 3 ≤ n-1 by omega)
  have y := Nat.mul_le_mul_right (addRegs n k) (show 3 ≤ n-1 by omega)
  have z := Nat.mul_le_mul_right (addWords n k) (show 3 ≤ n-1 by omega)
  have u := Interval.upper n k
  simp only [Nat.mul_assoc] at u
  unfold treeGates treeRegs treeWords Tree.count
  dsimp only
  omega

/-- Strict savings against the tree that uses all indices at every node. -/
theorem robustRecA2B_vs_robustKsA2B (n k : ℕ) :
    let c := robustRecA2B n k
    let b := robustKsA2B n k
    (c.size < b.size ↔ 2 ≤ n) ∧ (c.regCount < b.regCount ↔ 2 ≤ n) ∧
    (c.randCount < b.randCount ↔ 3 ≤ n) ∧ c.depth regCost = b.depth regCost ∧
    (c.depth regCost < b.depth regCost ↔ False) := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustKsA2B_cost n k
  rw [g,q,w,d,(robustRecA2B_cost n k).2.2.2]
  by_cases hn : 4 ≤ n
  · obtain ⟨a,b,c⟩ := large n k hn
    exact ⟨iff_of_true a (by omega),iff_of_true b (by omega),iff_of_true c (by omega),
      rfl,iff_false_intro (lt_irrefl _)⟩
  obtain ⟨a,b,c,_⟩ := robustRecA2B_cost n k
  rw [a,b,c]
  have e := totals n k
  have j := one_le_ksRounds k
  interval_cases n <;> norm_num [show Nat.clog 2 0 = 0 by decide,show Nat.clog 2 1 = 0 by decide,
    show Nat.clog 2 2 = 1 by decide,show Nat.clog 2 3 = 2 by decide,
    lengths,squares,Rec.treeSum_split _ (by decide : 2 ≤ 3),
    Rec.treeSum_split _ (by decide : 2 ≤ 2), Rec.treeSum_leaf _ (by decide : 0 < 2),
    Rec.treeSum_leaf _ (by decide : 1 < 2),
    waitCost,treeGates,treeRegs,treeWords,Tree.count,addGates,addRegs,addWords,addDepth,
    gates,regs,Product.pairs] at e ⊢ <;> omega

/-- Extra combinational gates against the SNI tree with the original prefix adder. -/
def intervalExtra (n k : ℕ) :=
  (ksRounds k+1)*squares n - (2*lengths n + 2*(n-1))

/-- Random words saved against either SNI implementation. -/
def intervalSaved (n k : ℕ) := (ksRounds k+1)*(squares n - lengths n)/2

private theorem rec_totals (n k : ℕ) :
    let j := ksRounds k
    (recA2B n k).size + (1+3*(j-1))*lengths n =
      (8+9*(j-1))*squares n + 2*(n-1) ∧
    2*(recA2B n k).randCount + (3*j+1)*lengths n = (3*j+1)*squares n := by
  have g := polynomial (Rec.gates k) (8+9*(ksRounds k-1)) (1+3*(ksRounds k-1)) 2 1 0
    (by intro i _; simpa using Rec.gates_eq k i) n
  have w := polynomial (Rec.words k) (3*ksRounds k+1) (3*ksRounds k+1) 0 2 0 (by
    intro i _
    rw [Rec.words_eq,Nat.mul_left_comm 2,← Nat.mul_add,Rec.pairs]
    simp) n
  rw [recA2B_size,recA2B_randCount]
  simpa [recA2BGates,recA2BRand] using And.intro g w

/-- Exact additional registers, additional combinational gates and saved words. -/
theorem robustRecA2B_overhead (n k : ℕ) :
    let c := robustRecA2B n k
    let b := recA2B n k
    let a := xorRecA2B n k
    c.size = b.size + c.regCount + intervalExtra n k ∧
    c.size = a.size + c.regCount + intervalExtra n k + Rec.treeSum (RefreshKS.saving k) n ∧
    c.randCount + intervalSaved n k = b.randCount ∧
    c.randCount + intervalSaved n k = a.randCount := by
  dsimp only
  obtain ⟨u,v⟩ := xorRecA2B_savings n k
  obtain ⟨g,q,w,_⟩ := robustRecA2B_cost n k
  have h := totals n k
  have b := rec_totals n k
  have r := one_le_ksRounds k
  have e (z : ℕ) : (ksRounds k-1)*z + z = ksRounds k*z := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel r]
  have x := e (lengths n)
  have y := e (squares n)
  obtain ⟨hl,hs,_⟩ := moment_bounds n
  have p := Nat.le_mul_of_pos_left (squares n) r
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at b h
  rw [intervalExtra,intervalSaved,Nat.mul_sub _ (squares n) (lengths n),
    Nat.add_mul,Nat.add_mul,one_mul,one_mul]
  omega

/-- Both SNI circuits save gates and require more fresh words exactly at nonleaves. -/
theorem robustRecA2B_vs_recA2B (n k : ℕ) :
    let c := robustRecA2B n k
    let b := recA2B n k
    let a := xorRecA2B n k
    (b.size < c.size ↔ 2 ≤ n) ∧ (a.size < c.size ↔ 2 ≤ n) ∧
    (c.randCount < b.randCount ↔ 2 ≤ n) ∧ (c.randCount < a.randCount ↔ 2 ≤ n) := by
  dsimp only
  obtain ⟨g,g',w,w'⟩ := robustRecA2B_overhead n k
  by_cases hn : 2 ≤ n
  · obtain ⟨hl,hs,_⟩ := moment_bounds n
    have j := one_le_ksRounds k
    have pp := Nat.le_mul_of_pos_left (squares n) j
    have he : 0 < intervalExtra n k := by unfold intervalExtra; rw [Nat.succ_mul]; omega
    have hw : 0 < intervalSaved n k := by
      unfold intervalSaved
      have := Nat.le_mul_of_pos_left (squares n-lengths n) j
      rw [Nat.succ_mul]
      omega
    omega
  have z := robustRecA2B_cost n k
  have zz := recA2B_size n k
  have zw := recA2B_randCount n k
  have t := xorRecA2B_savings n k
  simp only [recA2BGates,recA2BRand,intervalGates,intervalRegs,intervalWords,Interval.count,
    Rec.treeSum_leaf _ (show n < 2 by omega)] at z zz zw t
  have h : waitCost n k (Nat.clog 2 n) = 0 := by interval_cases n <;> simp [waitCost]
  omega

end Masking.PINIMixed
