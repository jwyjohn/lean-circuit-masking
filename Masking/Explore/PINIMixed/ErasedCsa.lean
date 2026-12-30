/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryComparison
public import Masking.Explore.PINIConv.WordSaving

/-!
# Carry-save conversion as an ordinary word circuit

Register erasure removes all delay costs. A three-share block ends the
reduction one level earlier. Counting those blocks gives closed formulas
in the same share statistics as the direct conversion trees.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv Direct Pipeline Prefix
open Rec (treeSum treeSum_split)

/-- The carry-save A2B with all registers replaced by aliases. -/
def erasedCsaA2B (n k : ℕ) : Rec.Circuit n k := eraseRegisters (robustCsaA2B n k)

/-- Every input occurs and every output exists. -/
theorem erasedCsaA2B_valid (n k : ℕ) :
    (erasedCsaA2B n k).WellFormed ∧ (erasedCsaA2B n k).Complete :=
  eraseRegisters_valid _ (robustCsaA2B_valid n k)

/-- The output XOR equals the arithmetic input sum on every tape. -/
theorem erasedCsaA2B_implements (n k : ℕ) :
    Implements ((erasedCsaA2B n k).toGadget (wordInterp k))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) :=
  eraseRegisters_implements (robustCsaA2B_implements n k)

/-- Ordinary PINI at every order follows from robust PINI before erasure. -/
theorem erasedCsaA2B_isPINI (n k t : ℕ) :
    IsPINI ((erasedCsaA2B n k).toGadget (wordInterp k)) t :=
  eraseRegisters_isPINI (robustCsaA2B_isRobustPINI n k t)

/-- Probing security on private arithmetic inputs at the full order. -/
theorem erasedCsaA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((erasedCsaA2B (n+1) k).toGadget (wordInterp k))
      (addEncoding (n+1) (BitVec k)) n :=
  (erasedCsaA2B_isPINI _ _ n).isNI.isProbingSecure (addEncoding_isPrivate n (BitVec k))

namespace Pipeline.CSA

/-- Number of three-input leaves in the balanced reduction. -/
def triples (n : ℕ) := treeSum (fun i => if i = 3 then 1 else 0) n

/-- The two children of an internal node contribute their own statistics. -/
theorem sums (n : ℕ) (hn : 4 ≤ n) :
    let l := n/2
    let r := n-l
    pairCount n = pairCount l + pairCount r + Product.pairs n ∧
    mass n = mass l + mass r + n ∧
    triples n = triples l + triples r ∧
    leftCount n = leftCount l + leftCount r + l := by
  have h : 2 ≤ n := by omega
  simp only [← tree_pairs,← tree_mass,← tree_left,triples]
  rw [treeSum_split _ h,treeSum_split id h,
    treeSum_split (fun i => if i = 3 then 1 else 0) h,treeSum_split (fun i => i/2) h]
  simp [Product.pairs,show n ≠ 3 by omega]

private theorem local_diff (n : ℕ) (hn : 4 ≤ n) :
    gateStep n = regStep n + 20*Product.pairs n + 18*n := by
  have p : 2*Product.pairs n + n = n^2 := Rec.pairs n
  have e : n*(n-1)+n = n^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),pow_two]
  have g : Prefix.gates n + 4*n = 9*n^2 := by unfold Prefix.gates; nlinarith
  have r : regs n + n = 4*n^2 := by unfold regs; nlinarith
  simp only [gateStep,regStep,ite_eq_right (by omega : n ≠ 2),ite_eq_right (by omega : n ≠ 3)]
  omega

/-- Delays cancel. The corrections for early leaves are linear in n and triples. -/
theorem account (n : ℕ) (hn : 2 ≤ n) :
    treeSum gateStep n + 27*n + 29*triples n =
      treeSum regStep n + 20*pairCount n + 18*mass n ∧
    treeSum wordStep n + n + 2*triples n = 2*pairCount n ∧
    treeSum regStep n + 2*mass n ≤ treeSum gateStep n + n ∧
    treeSum regStep n ≤ treeSum gateStep n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 4 ≤ n
    · obtain ⟨hp,hm,ht,_⟩ := sums n h
      have a := ih (n/2) (by omega) (by omega)
      have b := ih (n-n/2) (by omega) (by omega)
      have w : wordStep n = 2*Product.pairs n := by
        simp [wordStep,show n ≠ 2 by omega,show n ≠ 3 by omega]
      rw [treeSum_split gateStep hn,treeSum_split regStep hn,treeSum_split wordStep hn,
        local_diff n h,w,hp,hm,ht]
      omega
    rw [← tree_pairs,← tree_mass,triples]
    interval_cases n <;> norm_num [treeSum_split _ (by decide : 2 ≤ 3),
      treeSum_split _ (by decide : 2 ≤ 2),Rec.treeSum_leaf _ (by decide : 1 < 2),
      gateStep,regStep,wordStep]

/-- Gate cost independent of the number of rounds, for n at least two. -/
def baseG (n : ℕ) := 20*pairCount n + 18*mass n - (25*n+29*triples n)

/-- Gate cost per prefix round. -/
def rateG (n : ℕ) := 20*Product.pairs n + 7*n

/-- Random words independent of the number of rounds. -/
def baseW (n : ℕ) := 2*pairCount n - (n+2*triples n)

/-- Erasure leaves two copies of the carry product per prefix round. -/
theorem adder_diff (n k : ℕ) :
    addGates n k = addRegs n k + 2*n + ksRounds k*rateG n := by
  obtain ⟨g,r⟩ := Merge.savings n k
  have e : n^2 = 2*Product.pairs n+n := (Rec.pairs n).symm
  rw [Merge.gates,e,show 18*(2*Product.pairs n+n)-n = 36*Product.pairs n+17*n by omega] at g
  rw [Merge.regs,e] at r
  rw [← g,← r,rateG]
  ring

/-- Both the pair tree and the dense tree have a smaller constant gate charge. -/
theorem baseG_gt (n : ℕ) (hn : 2 ≤ n) : 2*mass n+(n-1) < baseG n := by
  have h := account n hn
  unfold baseG
  omega

end Pipeline.CSA
open CSA

/-- Exact erasure costs including zero and one share. -/
theorem erasedCsaA2B_cost (n k : ℕ) :
    (erasedCsaA2B n k).size = csaGates n k - csaRegs n k ∧
    (erasedCsaA2B n k).randCount = csaWords n k := by
  obtain ⟨a,b,c,_⟩ := robustCsaA2B_cost n k
  obtain ⟨g,w⟩ := eraseRegisters_cost _ (robustCsaA2B_marks n k)
  rw [a,b] at g
  exact ⟨by unfold erasedCsaA2B; omega,w.trans c⟩

/-- The two cost functions are affine in the number of prefix rounds. -/
theorem erasedCsaA2B_affine (n k : ℕ) (hn : 2 ≤ n) :
    (erasedCsaA2B n k).size = baseG n + ksRounds k*rateG n ∧
    (erasedCsaA2B n k).randCount = baseW n + ksRounds k*(2*Product.pairs n) := by
  have h := account n hn
  rw [(erasedCsaA2B_cost n k).1,(erasedCsaA2B_cost n k).2,csaGates,csaRegs,csaWords,
    ite_eq_left hn,ite_eq_left hn,ite_eq_left hn,adder_diff,addWords,baseG,baseW,
    Nat.mul_comm 2 (ksRounds k),Nat.mul_assoc (ksRounds k)]
  omega

end Masking.PINIMixed
