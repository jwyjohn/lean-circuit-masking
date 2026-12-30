/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.IntervalCosts
public import Masking.Explore.PINIMixed.IntervalComparison

/-!
# Price of the modulus and of the registers

The registered interval tree saves gates and registers at every
nontrivial split. Its tape uses the same index pairs as the registered
word tree, with more products per pair.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Interval PINIConv.Rec

namespace RegInterval

/-- Number of unordered pairs counted separately at each internal node. -/
def pairs (n : ℕ) := treeSum Product.pairs n

private theorem scale (f : ℕ → ℕ) (c n : ℕ) (e : ∀ i, f i = c * Product.pairs i) :
    treeSum f n = c * pairs n := by
  unfold pairs
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [treeSum_split _ hn, treeSum_split _ hn, ih (n/2) (by omega),
        ih (n-n/2) (by omega), e, Nat.mul_add, Nat.mul_add]
    simp [treeSum_leaf _ (show n < 2 by omega)]

/-- The three tapes use the same tree of unordered pairs. -/
theorem tapes (n k q : ℕ) :
    intervalQWords n k = (4*ksRounds k+1)*pairs n ∧
    intervalWords n k = 2*ksRounds k*pairs n ∧
    (recA2BQ n k q).randCount = (6*ksRounds k+2)*pairs n := by
  rw [(recA2BQ_cost n k q).2]
  exact ⟨scale (wordStep k) _ n (fun _ => rfl), scale (Merge.words k) _ n (fun _ => rfl),
    scale (PINIModQ.treeWords k) _ n (treeWords_eq k)⟩

private theorem pair_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n := by
  have := PINIConv.Rec.pairs n
  have e : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  rw [pairs, treeSum_split _ hn, Product.pairs]
  omega

private theorem bound (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    treeSum f n ≤ (n-1) * f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have child (i : ℕ) (hi : i < n) : treeSum f i ≤ (i-1)*f n :=
        (ih i hi).trans (Nat.mul_le_mul_left _ (hf hi.le))
      have e : n-1 = (n/2-1) + (n-n/2-1) + 1 := by omega
      rw [treeSum_split _ hn,e,Nat.succ_mul,Nat.add_mul]
      exact Nat.add_le_add_right (Nat.add_le_add (child _ (by omega)) (child _ (by omega))) _
    rw [treeSum_leaf _ (by omega)]
    exact Nat.zero_le _

private theorem smaller (n k : ℕ) (hn : 2 ≤ n) :
    intervalQGates n k < (n-1)*RegSum.size n k + (2^Nat.clog 2 n-n)*(n*RegSum.depth k) ∧
    intervalQRegs n k < (n-1)*RegSum.registers n k + (2^Nat.clog 2 n-n)*(n*RegSum.depth k) := by
  have hw : wait n k (Nat.clog 2 n) ≤ (2^Nat.clog 2 n-n)*(n*RegSum.depth k) :=
    Nat.mul_le_mul (min_le_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have h (f : ℕ → ℕ) (hf : Monotone f) (a : ℕ) (ha : f n < a) :
      count f n k (Nat.clog 2 n) < (n-1)*a + (2^Nat.clog 2 n-n)*(n*RegSum.depth k) :=
    Nat.add_lt_add_of_lt_of_le ((bound f hf n).trans_lt
      (Nat.mul_lt_mul_of_pos_left ha (by omega))) hw
  rw [(RegSum.polynomial n k).1, (RegSum.polynomial n k).2]
  constructor
  · apply h (gateStep k)
    · intro a b ab
      unfold gateStep
      gcongr
    unfold gateStep
    omega
  apply h (regStep k)
  · intro a b ab
    unfold regStep
    gcongr
  unfold regStep
  simp only [Nat.add_mul]
  omega

private theorem tape_less (n k : ℕ) :
    intervalQWords n k < (n-1)*RegSum.words n k ↔ 3 ≤ n := by
  have h := (robustRecA2B_vs_robustKsA2B n k).2.2.1
  rw [(robustRecA2B_cost n k).2.2.1, (robustKsA2B_cost n k).2.2.1, (tapes n k 0).2.1,
    PINIMixed.treeWords, Prefix.addWords, Nat.mul_left_comm (n-1),
    Nat.mul_lt_mul_left (by have := one_le_ksRounds k; omega : 0 < 2*ksRounds k)] at h
  rw [(tapes n k 0).1, RegSum.words, Nat.mul_left_comm (n-1),
    Nat.mul_lt_mul_left (Nat.succ_pos _)]
  exact h

end RegInterval

/-- The interval implementation saves gates and registers from two shares,
and tape words from three shares. Register depths always agree. -/
theorem robustRecA2BQ_vs_robustA2BQ (n k q : ℕ) :
    let c := robustRecA2BQ n k q
    let b := robustA2BQ n k q
    (c.size < b.size ↔ 2 ≤ n) ∧ (c.regCount < b.regCount ↔ 2 ≤ n) ∧
    (c.randCount < b.randCount ↔ 3 ≤ n) ∧ c.depth regCost = b.depth regCost ∧
    (c.depth regCost < b.depth regCost ↔ False) := by
  obtain ⟨g,r,w,d⟩ := robustRecA2BQ_cost n k q
  obtain ⟨a,b,c,e⟩ := robustA2BQ_cost n k q
  dsimp only
  rw [g,r,w,d,a,b,c,e,RegInterval.tape_less]
  by_cases hn : 2 ≤ n
  · obtain ⟨u,v⟩ := RegInterval.smaller n k hn
    exact ⟨iff_of_true (by omega) hn, iff_of_true v hn, Iff.rfl, rfl,
      iff_false_intro (lt_irrefl _)⟩
  obtain ⟨u,v,_⟩ := RegInterval.small n k (by omega)
  rw [u,v]
  interval_cases n <;> simp

/-- For each nontrivial tree the modulus increases all four registered costs. -/
theorem robustRecA2BQ_vs_robustRecA2B (n k q : ℕ) :
    let c := robustRecA2BQ n k q
    let a := robustRecA2B n k
    (a.size < c.size ↔ 2 ≤ n) ∧ (a.regCount < c.regCount ↔ 2 ≤ n) ∧
    (a.randCount < c.randCount ↔ 2 ≤ n) ∧ (a.depth regCost < c.depth regCost ↔ 2 ≤ n) := by
  obtain ⟨g,r,w,d⟩ := robustRecA2BQ_cost n k q
  obtain ⟨a,b,c,e⟩ := robustRecA2B_cost n k
  dsimp only
  rw [g,r,w,d,a,b,c,e,treeDepth]
  by_cases hn : 2 ≤ n
  · have h := one_le_ksRounds k
    have hd := Nat.mul_lt_mul_of_pos_left
      (show Prefix.addDepth k < RegSum.depth k by unfold RegSum.depth; omega)
      (Nat.clog_pos (b := 2) (by decide) hn)
    have hw : waitCost n k (Nat.clog 2 n) ≤ RegInterval.wait n k (Nat.clog 2 n) :=
      Nat.mul_le_mul_left _ (by unfold RegSum.depth; omega)
    have hw' := RegInterval.pair_pos hn
    obtain ⟨wx,wy,_⟩ := RegInterval.tapes n k q
    have hp := Nat.mul_lt_mul_of_pos_right (show 2*ksRounds k < 4*ksRounds k+1 by omega) hw'
    rw [wx,wy]
    have f := RegInterval.totals n k
    have t := Interval.totals n k
    have hl := (moment_bounds n).1
    simp only [Nat.add_mul, Nat.mul_assoc] at f t
    omega
  obtain ⟨u,v,z⟩ := RegInterval.small n k (by omega)
  rw [u,v,z]
  interval_cases n <;> simp [intervalGates,intervalRegs,intervalWords,Interval.count,waitCost,
    treeSum_leaf _ (by decide : 0 < 2), treeSum_leaf _ (by decide : 1 < 2)]

private theorem ordinary (n k q : ℕ) :
    (recA2BQ n k q).size + 4*(ksRounds k-1)*lengths n =
      (18+14*(ksRounds k-1))*squares n + lengths n + 2*(n-1) := by
  rw [(recA2BQ_cost n k q).1]
  have e := polynomial (treeAdder k 0).nodeGates (18+14*(ksRounds k-1))
    (4*(ksRounds k-1)) 2 1 1 (by
      intro i _
      have hi : i ≤ i^2 := Nat.le_self_pow (by decide) _
      rw [treeGates_eq, one_mul, one_mul]
      have h := congrArg (fun t => (ksRounds k-1)*(2*t))
        (Nat.sub_add_cancel (by omega : 2*i ≤ 7*i^2))
      rw [Nat.mul_add, Nat.mul_add] at h
      nlinarith only [h]) n
  simpa only [one_mul, recA2BQGates] using e

/-- The exact excess of combinational gates and the word saving over the ordinary tree. -/
theorem robustRecA2BQ_overhead (n k q : ℕ) :
    let c := robustRecA2BQ n k q
    let a := recA2BQ n k q
    let j := ksRounds k
    c.size = a.size + c.regCount +
      ((6*j+1)*squares n + lengths n - (2*j*lengths n + 2*(n-1))) ∧
    c.randCount + (2*j+1)*RegInterval.pairs n = a.randCount := by
  obtain ⟨g,r,w,_⟩ := robustRecA2BQ_cost n k q
  obtain ⟨x,_,y⟩ := RegInterval.tapes n k q
  dsimp only
  rw [g,r,w,x,y]
  refine ⟨?_,by ring⟩
  have e := RegInterval.totals n k
  have a := ordinary n k q
  have hj := one_le_ksRounds k
  have s (z : ℕ) : (ksRounds k-1)*z + z = ksRounds k*z := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have hx := s (squares n)
  have hy := s (lengths n)
  obtain ⟨hl,hs,_⟩ := moment_bounds n
  have p := Nat.mul_le_mul_left (ksRounds k) hs
  rw [Nat.mul_left_comm] at p
  simp only [Nat.add_mul, Nat.mul_assoc, one_mul] at e a ⊢
  omega

/-- At two or more shares the ordinary circuit saves gates and the registered one saves words. -/
theorem robustRecA2BQ_vs_recA2BQ (n k q : ℕ) :
    let c := robustRecA2BQ n k q
    let a := recA2BQ n k q
    (a.size < c.size ↔ 2 ≤ n) ∧ (c.randCount < a.randCount ↔ 2 ≤ n) ∧
    (0 < c.regCount ↔ 2 ≤ n) ∧ (0 < c.depth regCost ↔ 2 ≤ n) := by
  dsimp only
  by_cases hn : 2 ≤ n
  · obtain ⟨g,w⟩ := robustRecA2BQ_overhead n k q
    obtain ⟨_,r,_,d⟩ := robustRecA2BQ_vs_robustRecA2B n k q
    have hr := r.mpr hn
    have hd := d.mpr hn
    have h := RegInterval.pair_pos hn
    have u : 0 < (2*ksRounds k+1)*RegInterval.pairs n := by positivity
    omega
  obtain ⟨a,b,c,d⟩ := robustRecA2BQ_cost n k q
  obtain ⟨x,y,z⟩ := RegInterval.small n k (by omega)
  rw [a,b,c,d,x,y,z,(recA2BQ_cost n k q).2,recA2BQRand,treeSum_leaf _ (by omega)]
  interval_cases n <;> simp

end Masking.PINIModQ
