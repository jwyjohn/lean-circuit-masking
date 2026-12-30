/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ErasedWords

/-!
# Gate comparisons for the erased carry-save conversion

At three or more shares the gate and random word comparisons with the
pair tree agree. The dense tree gives a separate width threshold.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv Direct Pipeline
open Rec (treeSum_split treeSum_leaf)
namespace Pipeline.CSA

/-- Gate saving per additional prefix round against the dense tree. -/
def denseRate (n : ℕ) := 14*pairCount n + 5*mass n - rateG n

/-- The dense tree has a fixed charge as well as a charge per round. -/
def denseBase (n : ℕ) := 2*mass n+(n-1)

private theorem leaves (n : ℕ) (hn : 2 ≤ n) :
    3*triples n ≤ n ∧ n ≤ mass n ∧ (4 ≤ n → 2*n ≤ mass n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 4 ≤ n
    · obtain ⟨_,hm,ht,_⟩ := sums n h
      have := ih (n/2) (by omega) (by omega)
      have := ih (n-n/2) (by omega) (by omega)
      omega
    rw [← tree_mass,triples]
    interval_cases n <;> norm_num [treeSum_split _ (by decide : 2 ≤ 3),
      treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2)]

private theorem large (n : ℕ) (hn : 5 ≤ n) :
    let u := 20*pairCount n + 7*mass n
    rateG n < 14*pairCount n + 5*mass n ∧
    2*(u-rateG n) < baseG n ∧ baseG n < 3*(u-rateG n) := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨a,b⟩ := (left_bounds n h2).2.2 hn
  obtain ⟨c,_,d⟩ := leaves n h2
  have e := d (by omega)
  have r : 2*Product.pairs n+n = n^2 := Rec.pairs n
  have p := pair_partition n
  rw [tree_pairs] at p
  have t : n*(n-1)+n = n^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),pow_two]
  have sq : 5*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
  dsimp only [rateG,baseG]
  omega

/-- Exactly the share counts where enough rounds can save dense-tree gates. -/
theorem denseRate_pos (n : ℕ) : 0 < denseRate n ↔ 4 ≤ n := by
  by_cases h : 5 ≤ n
  · have := (large n h).1
    unfold denseRate
    omega
  interval_cases n <;> decide

private theorem compare (a b c d k : ℕ) (h : b < a) :
    (a+ksRounds k*c < b+ksRounds k*d ↔ wins a b (d-c) k) ∧
    (b+ksRounds k*d < a+ksRounds k*c ↔ ¬ wins a (b+1) (d-c) k) := by
  rw [wins_iff,wins_iff,Nat.mul_sub]
  omega

private theorem empty (n k : ℕ) (h : n < 2) :
    (erasedCsaA2B n k).size = 0 ∧ (pairRecA2B n k).size = 0 ∧
    (piniRecA2B n k).size = 0 := by
  rw [(erasedCsaA2B_cost n k).1,(pairRecA2B_cost n k).1,piniRecA2B_size_eq]
  simp [csaGates,csaRegs,h.not_ge,← tree_pairs,← tree_mass,treeSum_leaf _ h,
    show n-1 = 0 by omega]

end Pipeline.CSA
open CSA

/-- Both strict gate comparisons against the dense direct tree. -/
theorem erasedCsaA2B_dense_gates (n k : ℕ) :
    let a := (erasedCsaA2B n k).size
    let b := (piniRecA2B n k).size
    (a < b ↔ 2 ≤ n ∧ wins (baseG n) (denseBase n) (denseRate n) k) ∧
    (b < a ↔ 2 ≤ n ∧ ¬ wins (baseG n) (denseBase n+1) (denseRate n) k) := by
  dsimp only
  by_cases hn : 2 ≤ n
  · have e : (piniRecA2B n k).size = denseBase n + ksRounds k*(14*pairCount n+5*mass n) := by
      rw [piniRecA2B_size_eq,denseBase]; ring
    rw [e,(erasedCsaA2B_affine n k hn).1,and_iff_right hn,and_iff_right hn]
    exact CSA.compare _ _ _ _ k (baseG_gt n hn)
  obtain ⟨a,_,b⟩ := CSA.empty n k (by omega)
  simp [a,b,hn]

/-- Both strict gate comparisons against the pair tree, including the two-share case. -/
theorem erasedCsaA2B_pair_gates (n k : ℕ) :
    let a := (erasedCsaA2B n k).size
    let b := (pairRecA2B n k).size
    (a < b ↔ (n = 3 ∧ 4 ≤ k) ∨ (n = 4 ∧ 10 ≤ k) ∨ (5 ≤ n ∧ 6 ≤ k)) ∧
    (b < a ↔ n = 2 ∨ (n = 3 ∧ k ≤ 3) ∨ (4 ≤ n ∧ k ≤ 5)) := by
  dsimp only
  by_cases hn : 2 ≤ n
  · have e : (pairRecA2B n k).size = ksRounds k*(20*pairCount n+7*mass n) := by
      rw [(pairRecA2B_cost n k).1]; ring
    rw [(erasedCsaA2B_affine n k hn).1,e]
    have hj := one_le_ksRounds k
    have f (d : ℕ) (hd : 0 < d) : d < ksRounds k ↔ 2^d+1 < k := by
      simpa [wins,hd.ne'] using (wins_iff d 0 1 k).symm
    have c1 := f 1 (by decide)
    have c2 := f 2 (by decide)
    have c3 := f 3 (by decide)
    norm_num at c1 c2 c3
    by_cases h : 5 ≤ n
    · let u := 20*pairCount n+7*mass n
      obtain ⟨d,p,q⟩ := CSA.large n h
      have hu : rateG n ≤ u := by unfold u; omega
      have he : ksRounds k*u = ksRounds k*rateG n + ksRounds k*(u-rateG n) := by
        rw [← Nat.mul_add,Nat.add_sub_of_le hu]
      rw [he]
      by_cases hc : 2 < ksRounds k
      · have := Nat.mul_le_mul_right (u-rateG n) (show 3 ≤ ksRounds k from hc)
        unfold u at *
        omega
      · have := Nat.mul_le_mul_right (u-rateG n) (le_of_not_gt hc)
        unfold u at *
        omega
    interval_cases n <;>
      norm_num [baseG,rateG,triples,← tree_pairs,← tree_mass,Product.pairs,
        treeSum_split _ (by decide : 2 ≤ 4),treeSum_split _ (by decide : 2 ≤ 3),
        treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2)] <;> omega
  obtain ⟨a,b,_⟩ := CSA.empty n k (by omega)
  omega

end Masking.PINIMixed
