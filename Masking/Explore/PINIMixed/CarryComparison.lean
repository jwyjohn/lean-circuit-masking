/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryBounds

/-!
# Strict comparisons with the registered addition trees

After cancellation of the common prefix adder, compare a fixed charge
with a number of delay lines and a multiple of the prefix round count.
The quotient gives a width threshold that depends only on the share count.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open PINIConv.Rec (treeSum treeSum_split treeSum_leaf)

namespace Pipeline.CSA

/-- A fixed cost a beats b plus c per round in these widths. -/
def wins (a b c k : ℕ) : Prop :=
  a < b ∨ (0 < c ∧ ((a-b)/c = 0 ∨ 2^((a-b)/c)+1 < k))

/-- Invert the dependence on the word width, including the first round. -/
theorem wins_iff (a b c k : ℕ) : wins a b c k ↔ a < b + ksRounds k*c := by
  unfold wins
  by_cases hc : 0 < c
  · have h := Nat.lt_clog_iff_pow_lt (b := 2) (x := k-1) (y := (a-b)/c) (by decide)
    have e : (a-b)/c < ksRounds k ↔ a-b < ksRounds k*c := Nat.div_lt_iff_lt_mul hc
    have := Nat.zero_le ((a-b)/c)
    have := Nat.zero_le (2^((a-b)/c))
    unfold ksRounds at *
    omega
  simp [show c = 0 by omega]

/-- The root-independent charges of the two child trees at one round. -/
def children (f : ℕ → ℕ) (n : ℕ) := treeSum f (n/2) + treeSum f (n-n/2)

/-- Number of short leaves in a nonempty tree, zero for the empty tree. -/
def shortCount (n : ℕ) := min n (2^Nat.clog 2 n-n)

private theorem scale (f g : ℕ → ℕ) (j : ℕ) (e : ∀ i, f i = j*g i) (n : ℕ) :
    treeSum f n = j*treeSum g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · rw [treeSum_split f h,treeSum_split g h,ih _ (by omega),ih (n-n/2) (by omega),e n]
      ring
    rw [treeSum_leaf _ (by omega : n < 2),treeSum_leaf _ (by omega : n < 2),Nat.mul_zero]

/-- Separate the final root merge from the charges for the two subtrees. -/
theorem separate (n k : ℕ) (hn : 2 ≤ n) :
    let j := ksRounds k
    let u := shortCount n
    intervalGates n k + 4*n = addGates n k + 2*u + j*(children (Merge.gates 1) n + 2*u) ∧
    intervalRegs n k + 2*n = addRegs n k + 2*u + j*(children (Merge.regs 1) n + 2*u) ∧
    intervalWords n k = addWords n k + j*children (Merge.words 1) n := by
  have h1 : ksRounds 1 = 1 := by decide
  have s (f : ℕ → ℕ → ℕ) (hf : ∀ i, f k i = ksRounds k*f 1 i) :
      treeSum (f k) n = ksRounds k*children (f 1) n + f k n := by
    rw [treeSum_split _ hn,scale _ _ _ hf,scale _ _ _ hf,children,Nat.mul_add]
  have g := s Merge.gates (by simp [Merge.gates,h1])
  have q := s Merge.regs (by simp [Merge.regs,h1])
  have w := s Merge.words (by intro i; rw [Merge.words,Merge.words,addWords,addWords,h1]; ring)
  obtain ⟨hg,hq⟩ := Merge.savings n k
  have he : Interval.waitCost n k (Nat.clog 2 n) =
      2*shortCount n + ksRounds k*(2*shortCount n) := by
    unfold Interval.waitCost shortCount addDepth
    ring
  dsimp only
  rw [intervalGates,intervalRegs,Interval.count,Interval.count,intervalWords,g,q,w,he,
    Nat.mul_add,Nat.mul_add]
  unfold Merge.words
  omega

private theorem full_large (n k : ℕ) (hn : 5 ≤ n) :
    csaGates n k < treeGates n k ∧ csaRegs n k < treeRegs n k ∧ csaWords n k < treeWords n k := by
  obtain ⟨a,b,c⟩ := reduction_le n
  obtain ⟨d,_,e,_,_,_⟩ := add_bounds n k (by omega)
  have p : 5*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  have := Nat.le_mul_of_pos_left (n^2) (one_le_ksRounds k)
  have hx : 2*Product.pairs n + n = n^2 := PINIConv.Rec.pairs n
  have hy : 2*Product.pairs n ≤ addWords n k := by
    unfold addWords
    exact Nat.mul_le_mul_right _ (by have := one_le_ksRounds k; omega)
  have x := Nat.mul_le_mul_right (addGates n k) (show 4 ≤ n-1 by omega)
  have y := Nat.mul_le_mul_right (addRegs n k) (show 4 ≤ n-1 by omega)
  have z := Nat.mul_le_mul_right (addWords n k) (show 4 ≤ n-1 by omega)
  simp only [csaGates,csaRegs,csaWords,ite_eq_left (show 2 ≤ n by omega),
    treeGates,treeRegs,treeWords,Tree.count]
  omega

/-- Strict savings in counts against the full-width tree start at three shares. -/
theorem full (n k : ℕ) :
    (csaGates n k < treeGates n k ↔ 3 ≤ n) ∧ (csaRegs n k < treeRegs n k ↔ 3 ≤ n) ∧
    (csaWords n k < treeWords n k ↔ 3 ≤ n) := by
  by_cases hn : 5 ≤ n
  · have h := full_large n k hn
    exact ⟨iff_of_true h.1 (by omega),iff_of_true h.2.1 (by omega),iff_of_true h.2.2 (by omega)⟩
  have h := one_le_ksRounds k
  interval_cases n <;>
    norm_num [csaGates,csaRegs,csaWords,treeGates,treeRegs,treeWords,Tree.count,
      treeSum_split _ (by decide : 2 ≤ 4),treeSum_split _ (by decide : 2 ≤ 3),
      treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2),
      gateStep,regStep,wordStep,wait,show Nat.clog 2 4 = 2 by decide,show Nat.clog 2 3 = 2 by decide,
      show Nat.clog 2 2 = 1 by decide,addGates,addRegs,addWords,addDepth,gates,regs,
      Product.pairs] <;> omega

end Pipeline.CSA
open CSA

/-- The interval comparison has a separate width threshold for each resource. -/
theorem robustCsaA2B_vs_robustRecA2B (n k : ℕ) :
    let a := robustCsaA2B n k
    let b := robustRecA2B n k
    let u := 2*shortCount n
    (a.size < b.size ↔ wins (treeSum gateStep n + 4*n) u (children (Merge.gates 1) n + u) k) ∧
    (a.regCount < b.regCount ↔ wins (treeSum regStep n + 2*n) u (children (Merge.regs 1) n + u) k) ∧
    (a.randCount < b.randCount ↔ wins (treeSum wordStep n) 0 (children (Merge.words 1) n) k) ∧
    (a.depth regCost < b.depth regCost ↔ shorter n k) := by
  obtain ⟨g,q,w,d⟩ := robustCsaA2B_cost n k
  obtain ⟨G,Q,W,D⟩ := robustRecA2B_cost n k
  dsimp only
  rw [g,q,w,d,G,Q,W,D,wins_iff,wins_iff,wins_iff,depth_lt]
  by_cases hn : 2 ≤ n
  · have e := separate n k hn
    simp only [csaGates,csaRegs,csaWords,ite_eq_left hn,iff_self,and_true]
    omega
  interval_cases n <;> norm_num [csaGates,csaRegs,csaWords,intervalGates,intervalRegs,intervalWords,
    Interval.count,Interval.waitCost,shortCount,children,treeSum_leaf _ (by decide : 1 < 2),
    treeSum_leaf _ (by decide : 0 < 2)]

/-- Against the tree on all indices, every count decreases from three shares. -/
theorem robustCsaA2B_vs_robustKsA2B (n k : ℕ) :
    let a := robustCsaA2B n k
    let b := robustKsA2B n k
    (a.size < b.size ↔ 3 ≤ n) ∧ (a.regCount < b.regCount ↔ 3 ≤ n) ∧
    (a.randCount < b.randCount ↔ 3 ≤ n) ∧ (a.depth regCost < b.depth regCost ↔ shorter n k) := by
  obtain ⟨g,q,w,d⟩ := robustCsaA2B_cost n k
  obtain ⟨G,Q,W,D⟩ := robustKsA2B_cost n k
  dsimp only
  rw [g,q,w,d,G,Q,W,D]
  exact ⟨(full n k).1,(full n k).2.1,(full n k).2.2,depth_lt n k⟩

end Masking.PINIMixed
