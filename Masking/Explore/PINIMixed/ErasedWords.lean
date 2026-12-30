/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ErasedCsa

/-!
# Random word comparisons after erasure

The carry-save circuit pays a fixed charge and two pair charges per
round at the root. The pair tree pays at every node in every round.
Four shares at three rounds give an exact tie.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv Direct Pipeline
open Rec (treeSum_split treeSum_leaf)
namespace Pipeline.CSA

/-- Bounds for the number of smaller-child positions in all splits. -/
theorem left_bounds (n : ℕ) (hn : 2 ≤ n) :
    4*leftCount n ≤ n^2 ∧ n+2*triples n ≤ 2*leftCount n+1 ∧
    (5 ≤ n → 4*leftCount n < n^2 ∧ n+2*triples n < 2*leftCount n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 4 ≤ n
    · obtain ⟨_,_,ht,hl⟩ := sums n h
      let a := n/2
      let b := n-a
      have ha : 2 ≤ a := by unfold a; omega
      have hb : 2 ≤ b := by unfold b a; omega
      have e : a+b = n := by unfold b a; omega
      obtain ⟨u,v,_⟩ := ih a (by omega) ha
      obtain ⟨w,z,_⟩ := ih b (by omega) hb
      have p : a^2+b^2+4*a ≤ n^2 := by
        rw [← e]; nlinarith [Nat.mul_le_mul_left a hb]
      have q (h5 : 5 ≤ n) : a^2+b^2+4*a < n^2 := by
        have h3 : 3 ≤ b := by unfold b a; omega
        rw [← e]; nlinarith [Nat.mul_le_mul_left a h3]
      change leftCount n = leftCount a + leftCount b + a at hl
      change triples n = triples a + triples b at ht
      refine ⟨by omega,by omega,fun h5 => ?_⟩
      have := q h5
      omega
    rw [← tree_left,triples]
    interval_cases n <;> norm_num [treeSum_split _ (by decide : 2 ≤ 3),
      treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2)]

private theorem cuts (k : ℕ) :
    (1 < ksRounds k ↔ 4 ≤ k) ∧ (2 < ksRounds k ↔ 6 ≤ k) ∧ (3 < ksRounds k ↔ 10 ≤ k) := by
  have a := wins_iff 1 0 1 k
  have b := wins_iff 2 0 1 k
  have c := wins_iff 3 0 1 k
  norm_num [wins] at a b c
  omega

private theorem charges (n : ℕ) (hn : 5 ≤ n) :
    let q := Product.pairs n
    let p := pairCount n
    4*(p-q) < baseW n ∧ baseW n < 6*(p-q) ∧
    baseW n + n + 2*triples n = 2*p ∧ p + leftCount n = 2*q := by
  have h2 : 2 ≤ n := by omega
  have a := (account n h2).2.1
  have b := (left_bounds n h2).2.2 hn
  have p := pair_partition n
  rw [tree_pairs] at p
  have e : n*(n-1)+n = n^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),pow_two]
  have r : 2*Product.pairs n+n = n^2 := Rec.pairs n
  dsimp only [baseW]
  omega

private theorem small (n k : ℕ) (hn : n < 2) :
    (erasedCsaA2B n k).randCount = 0 ∧ (pairRecA2B n k).randCount = 0 ∧
    (piniRecA2B n k).randCount = 0 := by
  rw [(erasedCsaA2B_cost n k).2,(pairRecA2B_cost n k).2,piniRecA2B_randCount_eq]
  simp [csaWords,hn.not_ge,← tree_pairs,treeSum_leaf _ hn]

end Pipeline.CSA
open CSA

/-- Exact width ranges for fewer random words on either side of the pair comparison. -/
theorem erasedCsaA2B_pair_words (n k : ℕ) :
    let a := (erasedCsaA2B n k).randCount
    let b := (pairRecA2B n k).randCount
    (a < b ↔ (n = 3 ∧ 4 ≤ k) ∨ (n = 4 ∧ 10 ≤ k) ∨ (5 ≤ n ∧ 6 ≤ k)) ∧
    (b < a ↔ (n = 3 ∧ k ≤ 3) ∨ (4 ≤ n ∧ k ≤ 5)) := by
  dsimp only
  by_cases h : 2 ≤ n
  · rw [(erasedCsaA2B_affine n k h).2,(pairRecA2B_cost n k).2]
    have hj := one_le_ksRounds k
    have cut := CSA.cuts k
    by_cases hn : 5 ≤ n
    · obtain ⟨u,v,_,_⟩ := CSA.charges n hn
      have hp := Direct.root_le n h
      change Product.pairs n ≤ pairCount n at hp
      have e : 2*ksRounds k*pairCount n =
          ksRounds k*(2*Product.pairs n) + ksRounds k*(2*(pairCount n-Product.pairs n)) := by
        rw [← Nat.mul_add,← Nat.mul_add,Nat.add_sub_of_le hp]; ring
      rw [e]
      by_cases hc : 2 < ksRounds k
      · have := Nat.mul_le_mul_right (2*(pairCount n-Product.pairs n))
          (show 3 ≤ ksRounds k from hc)
        omega
      · have := Nat.mul_le_mul_right (2*(pairCount n-Product.pairs n)) (le_of_not_gt hc)
        omega
    interval_cases n <;>
      norm_num [baseW,triples,← tree_pairs,Product.pairs,treeSum_split _ (by decide : 2 ≤ 4),
        treeSum_split _ (by decide : 2 ≤ 3),treeSum_split _ (by decide : 2 ≤ 2),
        treeSum_leaf _ (by decide : 1 < 2)] <;> omega
  obtain ⟨a,b,_⟩ := CSA.small n k (by omega)
  omega

/-- Only the first round can favor the dense tree in random words. -/
theorem erasedCsaA2B_dense_words (n k : ℕ) :
    let a := (erasedCsaA2B n k).randCount
    let b := (piniRecA2B n k).randCount
    (a < b ↔ 2 ≤ n ∧ (4 ≤ k ∨ leftCount n < n+2*triples n)) ∧
    (b < a ↔ 2 ≤ n ∧ k ≤ 3 ∧ n+2*triples n < leftCount n) := by
  dsimp only
  by_cases h : 2 ≤ n
  · rw [(erasedCsaA2B_affine n k h).2,piniRecA2B_randCount_eq]
    have hj := one_le_ksRounds k
    have cut := (CSA.cuts k).1
    by_cases hn : 5 ≤ n
    · obtain ⟨u,v,a,b⟩ := CSA.charges n hn
      have hp : 2*Product.pairs n ≤ 3*pairCount n := by
        have e : Product.pairs n ≤ pairCount n := Direct.root_le n h
        omega
      by_cases hc : 1 < ksRounds k
      · have e : 3*ksRounds k*pairCount n = ksRounds k*(2*Product.pairs n) +
            ksRounds k*(3*pairCount n-2*Product.pairs n) := by
          rw [← Nat.mul_add,Nat.add_sub_of_le hp]; ring
        rw [e]
        have := Nat.mul_le_mul_right (3*pairCount n-2*Product.pairs n)
          (show 2 ≤ ksRounds k from hc)
        omega
      rw [show ksRounds k = 1 by omega]
      omega
    interval_cases n <;>
      norm_num [baseW,triples,← tree_pairs,← tree_left,Product.pairs,
        treeSum_split _ (by decide : 2 ≤ 4),treeSum_split _ (by decide : 2 ≤ 3),
        treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2)] <;> omega
  obtain ⟨a,_,b⟩ := CSA.small n k (by omega)
  omega

end Masking.PINIMixed
