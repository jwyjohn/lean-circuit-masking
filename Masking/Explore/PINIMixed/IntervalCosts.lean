/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustRecA2B
public import Masking.Explore.PINIModQ.TreeCost

/-!
# Exact interval costs

The two sums over internal nodes count the block lengths and their
squares. They give all three program counts, including for odd splits.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix PINIConv.Rec

namespace Pipeline.Interval

/-- The lengths of all internal blocks, summed with multiplicity. -/
def lengths := treeSum id

/-- Sum of the squares of the internal block lengths. -/
def squares := treeSum (fun i => i^2)

/-- Lift a quadratic identity at internal nodes to the entire tree. -/
theorem polynomial (f : ℕ → ℕ) (a b c d e : ℕ)
    (hf : ∀ i, 2 ≤ i → d*f i + b*i = a*i^2 + e*i + c) (n : ℕ) :
    d*treeSum f n + b*lengths n = a*squares n + e*lengths n + c*(n-1) := by
  unfold lengths squares
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hl := ih (n/2) (by omega)
      have hr := ih (n-n/2) (by omega)
      have he : n-1 = (n/2-1)+(n-n/2-1)+1 := by omega
      rw [treeSum_split f hn,treeSum_split id hn,treeSum_split (fun i => i^2) hn,he]
      simp only [id_eq,Nat.mul_add,Nat.mul_one]
      have := hf n hn
      omega
    simp [treeSum_leaf _ (show n < 2 by omega),show n-1 = 0 by omega]

/-- On a perfect tree, each internal level contains all leaves. -/
theorem moments_pow (m : ℕ) :
    lengths (2^m) = m*2^m ∧ squares (2^m) = 2*2^m*(2^m-1) := by
  refine ⟨PINIModQ.treeSum_id_pow m,?_⟩
  simpa [squares] using treeSum_pow (fun i => i^2) 1 0 0 1 (by simp) m

/-- Each product uses one word per unordered pair. -/
theorem words_eq (k i : ℕ) : Merge.words k i + ksRounds k * i = ksRounds k * i^2 := by
  rw [Merge.words,addWords,Product.pairs,Nat.mul_comm 2, Nat.mul_assoc,← Nat.mul_add,pairs]

/-- Cost identities with all subtractions moved across the equality. -/
theorem totals (n k : ℕ) :
    let j := ksRounds k
    let u := waitCost n k (Nat.clog 2 n)
    intervalGates n k + j * lengths n = 18*j*squares n + u ∧
    intervalRegs n k = 8*j*squares n + 2*j*lengths n + u ∧
    intervalWords n k + j * lengths n = j*squares n := by
  have g := polynomial (Merge.gates k) (18*ksRounds k) (ksRounds k) 0 1 0 (by
    intro i hi
    have : i ≤ i^2 := Nat.le_self_pow (by decide) _
    rw [one_mul,Merge.gates,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    ring) n
  have q := polynomial (Merge.regs k) (8*ksRounds k) 0 0 1 (2*ksRounds k)
    (by intro i _; unfold Merge.regs; ring) n
  have w := polynomial (Merge.words k) (ksRounds k) (ksRounds k) 0 1 0
    (by intro i _; simpa using words_eq k i) n
  simp only [one_mul,zero_mul,Nat.add_zero] at g q w
  unfold intervalGates intervalRegs intervalWords count
  dsimp only
  omega

/-- Extra registers needed to bring the shorter child up to the longer child's depth. -/
def balance (l r k : ℕ) := (2^Nat.clog 2 r - 2^Nat.clog 2 l) * addDepth k

/-- The right child fixes the height. -/
theorem height {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 (n-n/2)+1 := by
  rw [Nat.clog_of_two_le (by decide) hn,show (n+2-1)/2 = n-n/2 by omega]

/-- Delay lines at a split consist of both child delays and the balancing registers. -/
theorem wait_split (n k : ℕ) (hn : 2 ≤ n) :
    let l := n/2
    let r := n-l
    waitCost n k (Nat.clog 2 n) =
      waitCost l k (Nat.clog 2 l) + waitCost r k (Nat.clog 2 r) + balance l r k := by
  dsimp only
  have hl := fits_clog (n := n/2) (by omega)
  have hr := fits_clog (n := n-n/2) (by omega)
  have hp := (fits_clog (n := n) (by omega)).1
  rw [height hn,pow_succ] at hp
  have hm := Nat.pow_le_pow_right (n := 2) (by decide)
    (Nat.clog_mono_right 2 (show n/2 ≤ n-n/2 by omega))
  unfold Fits at hl hr
  unfold waitCost balance
  rw [height hn,pow_succ,← Nat.add_mul,← Nat.add_mul]
  apply congrArg (· * addDepth k)
  rw [min_eq_right (by omega),min_eq_right (by omega),min_eq_right (by omega)]
  omega

end Pipeline.Interval
open Interval

/-- The exact recurrence at every internal node. The right child is never shallower. -/
theorem robustRecA2B_split (n k : ℕ) (hn : 2 ≤ n) :
    let l := n/2
    let r := n-l
    let a := robustRecA2B l k
    let b := robustRecA2B r k
    let c := robustRecA2B n k
    c.size = a.size + b.size + Merge.gates k n + balance l r k ∧
    c.regCount = a.regCount + b.regCount + Merge.regs k n + balance l r k ∧
    c.randCount = a.randCount + b.randCount + Merge.words k n ∧
    c.depth regCost = max (a.depth regCost) (b.depth regCost) + addDepth k := by
  dsimp only
  simp only [(robustRecA2B_cost _ k).1,(robustRecA2B_cost _ k).2.1,
    (robustRecA2B_cost _ k).2.2.1,(robustRecA2B_cost _ k).2.2.2,
    intervalGates,intervalRegs,intervalWords,Interval.count,treeSum_split _ hn,
    treeDepth]
  have hd := Nat.mul_le_mul_right (addDepth k)
    (Nat.clog_mono_right 2 (show n/2 ≤ n-n/2 by omega))
  have hw := wait_split n k hn
  dsimp only at hw
  refine ⟨by omega,by omega,trivial,?_⟩
  rw [height hn,Nat.succ_mul,max_eq_right hd]

/-- Closed forms for a perfect tree of height m. -/
theorem robustRecA2B_pow (m k : ℕ) :
    let c := robustRecA2B (2^m) k
    let j := ksRounds k
    let s := 2*2^m*(2^m-1)
    let l := m*2^m
    c.size = 18*j*s - j*l ∧ c.regCount = 8*j*s + 2*j*l ∧
    c.randCount = j*s - j*l ∧ c.depth regCost = m*addDepth k := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustRecA2B_cost (2^m) k
  rw [g,q,w,d,treeDepth,Nat.clog_pow _ _ (by decide)]
  have e := totals (2^m) k
  simp only [(moments_pow m).1,(moments_pow m).2,waitCost,Nat.clog_pow 2 m (by decide),
    Nat.sub_self,min_eq_right (Nat.zero_le _),zero_mul,Nat.add_zero] at e
  omega

end Masking.PINIMixed
