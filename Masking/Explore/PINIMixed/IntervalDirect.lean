/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalMaskBounds
public import Masking.Explore.PINIConv.DirectB2ACost
public import Masking.Explore.PINIConv.SparseA2B

/-!
# Closed forms for the interval circuits and the direct conversions

Write each tree cost as a sum of pair charges, linear charges and
delays. The direct B2A converts only the tail of the mask vector.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv PINIConv.Direct Pipeline Prefix

namespace Pipeline.Interval

/-- Short leaves in the interval conversion. -/
def short (n : ℕ) := min n (2^Nat.clog 2 n - n)

/-- Number of delays of one addition depth, including both outer delay lines. -/
def delaysB (n : ℕ) := short n + n*Nat.clog 2 n + (n-1)*(Nat.clog 2 n+1)

private theorem moments (n : ℕ) :
    lengths n = mass n ∧ squares n = 2*pairCount n + mass n := by
  have e (i : ℕ) : i^2 = 2*(i*(i-1)/2) + 1*i + 0 := by simp [Rec.pairs]
  refine ⟨tree_mass n,?_⟩
  simpa [squares] using tree_poly 2 1 0 e n

/-- All three program counts for the interval A2B as finite sums over binary digits. -/
theorem countsA (n k : ℕ) :
    let c := robustRecA2B n k
    let j := ksRounds k
    let u := addDepth k * short n
    c.size = 36*j*pairCount n + 17*j*mass n + u ∧
    c.regCount = 16*j*pairCount n + 10*j*mass n + u ∧
    c.randCount = 2*j*pairCount n := by
  dsimp only
  obtain ⟨hg,hr,hw,_⟩ := robustRecA2B_cost n k
  rw [hg,hr,hw]
  have h := totals n k
  have e : waitCost n k (Nat.clog 2 n) = addDepth k * short n := Nat.mul_comm _ _
  simp only [(moments n).1,(moments n).2,e,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm (ksRounds k) 2] at h ⊢
  omega

private theorem full (n k : ℕ) :
    let j := ksRounds k
    let p := Product.pairs n
    addGates n k = 36*j*p + 17*j*n + 4*n ∧
    addRegs n k = 16*j*p + 10*j*n + 2*n ∧
    addWords n k = 2*j*p := by
  obtain ⟨g,r⟩ := Merge.savings n k
  have e : n^2 = 2*Product.pairs n + n := (Rec.pairs n).symm
  rw [Merge.gates,e,show 18*(2*Product.pairs n+n)-n = 36*Product.pairs n+17*n by omega] at g
  rw [Merge.regs,e] at r
  dsimp only
  rw [← g,← r]
  exact ⟨by ring,by ring,rfl⟩

/-- All three B2A counts. The last addition sees all n shares. -/
theorem countsB (n k : ℕ) :
    let c := robustRecB2A n k
    let j := ksRounds k
    let p := Product.pairs n
    let f := pairCount n + p
    let m := mass n + n
    let v := addDepth k * delaysB n
    c.size = 36*j*f + 17*j*m + v + 5*n + 4*(n-1) + n^2 ∧
    c.regCount = 16*j*f + 10*j*m + v + 3*n + (n-1) ∧
    c.randCount = 2*j*f + (n-1) + p := by
  obtain ⟨hg,hr,hw,_⟩ := robustRecB2A_cost n k
  obtain ⟨g,r,w,_⟩ := robustRecA2B_cost n k
  obtain ⟨ga,ra,wa⟩ := countsA n k
  rw [g] at ga
  rw [r] at ra
  rw [w] at wa
  obtain ⟨x,y,z⟩ := full n k
  dsimp only
  rw [hg,hr,hw,intervalMaskGates,intervalMaskRegs,intervalMaskWords,ga,ra,wa,x,y,z]
  unfold delaysB maskDepth treeDepth
  constructor
  · ring
  constructor <;> ring

/-- The direct B2A has a shorter mask tree and a shrinking refresh. -/
theorem directB (n k : ℕ) (hn : 2 ≤ n) :
    let c := piniRecB2A n k
    let j := ksRounds k
    let p := Product.pairs n
    let f := pairCount (n-1) + p
    let m := mass (n-1) + n
    c.size = 14*j*f + (5*j+2)*m + 3*(n-1) + 2*(p-3) ∧
    c.randCount = 3*j*f + (n-1) + (p-3) := by
  dsimp only
  rw [piniRecB2A_size_eq n k hn,piniRecB2A_randCount_eq n k hn,piniRecA2B_size_eq,
    piniRecA2B_randCount_eq,Direct.gates_eq,foldWords,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  simp only [Product.pairs,Nat.mul_add]
  exact ⟨by omega,trivial⟩

/-- The pair sum increases by twice the old share count minus its binary digit sum. -/
theorem pair_step (d : ℕ) :
    pairCount (d+1) + (Nat.digits 2 d).sum = pairCount d + 2*d := by
  have a := pair_partition d
  have b := pair_partition (d+1)
  rw [tree_pairs,leftCount] at a
  rw [tree_pairs,leftCount,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.add_mul,one_mul] at b
  have e : d*(d-1)+d = d*d := by
    cases d with
    | zero => decide
    | succ d => rw [Nat.succ_sub_one,← Nat.mul_succ]
  omega

/-- Deleting one leaf cannot increase either sum over the internal nodes. -/
theorem prev (n : ℕ) :
    pairCount (n-1) ≤ pairCount n ∧ pairCount n ≤ pairCount (n-1) + 2*n ∧
    mass (n-1) ≤ mass n := by
  cases n with
  | zero => simp
  | succ d =>
    have e := pair_step d
    have h := Nat.digit_sum_le 2 d
    rw [Nat.succ_sub_one,mass,mass,Finset.sum_range_succ]
    omega

end Pipeline.Interval
open Interval

/-- Extra combinational gates in the interval A2B over the direct A2B. -/
def directExtra (n k : ℕ) :=
  6*ksRounds k*pairCount n + 2*(ksRounds k-1)*mass n - (n-1)

private theorem enough (n k : ℕ) :
    n-1 ≤ 6*ksRounds k*pairCount n := by
  by_cases hn : 2 ≤ n
  · have h := root_le n hn
    have := Nat.mul_le_mul_right (n-1) hn
    have := Nat.le_mul_of_pos_left (pairCount n) (one_le_ksRounds k)
    rw [Nat.mul_assoc]
    omega
  omega

/-- Exact additional registers, combinational gates and word savings for
both direct A2B implementations. -/
theorem robustRecA2B_direct_overhead (n k : ℕ) :
    let c := robustRecA2B n k
    let a := piniRecA2B n k
    let s := sparseRecA2B n k
    c.size = a.size + c.regCount + directExtra n k ∧
    c.size = s.size + c.regCount + directExtra n k + leftCount n ∧
    c.randCount + ksRounds k*pairCount n = a.randCount ∧
    c.randCount + ksRounds k*pairCount n = s.randCount := by
  obtain ⟨g,r,w⟩ := countsA n k
  obtain ⟨gs,ws⟩ := sparseRecA2B_savings n k
  have t : (ksRounds k-1)*mass n + mass n = ksRounds k*mass n := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (one_le_ksRounds k)]
  have e := enough n k
  dsimp only
  rw [g,r,w,ws,← gs]
  rw [piniRecA2B_size_eq] at gs
  simp only [piniRecA2B_randCount_eq,directExtra,Nat.add_mul,Nat.mul_assoc] at *
  omega

/-- Both direct A2B circuits save gates and spend more words exactly at a split. -/
theorem robustRecA2B_vs_direct (n k : ℕ) :
    let c := robustRecA2B n k
    let a := piniRecA2B n k
    let s := sparseRecA2B n k
    (a.size < c.size ↔ 2 ≤ n) ∧ (s.size < c.size ↔ 2 ≤ n) ∧
    (c.randCount < a.randCount ↔ 2 ≤ n) ∧ (c.randCount < s.randCount ↔ 2 ≤ n) := by
  have h := robustRecA2B_direct_overhead n k
  dsimp only at h ⊢
  by_cases hn : 2 ≤ n
  · have hp := Nat.mul_pos (one_le_ksRounds k) ((pair_pos n).mpr hn)
    have r := (countsA n k).2.1
    rw [Nat.mul_assoc 16] at r
    omega
  have a := (robustRecA2B_vs_recA2B n k).2.1
  have b := (piniRecA2B_lt_iff n k).1
  have d := sparseRecA2B_lt_iff n k
  have : pairCount n = 0 := Nat.eq_zero_of_not_pos (mt (pair_pos n).mp hn)
  rw [this,mul_zero] at h
  omega

end Masking.PINIMixed
