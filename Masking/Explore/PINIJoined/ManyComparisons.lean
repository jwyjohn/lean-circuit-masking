/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.RegisteredTrees

/-!
# Length and width tests for compiled paths
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed Pipeline Prefix

/-- Compare a fixed charge against one with a nonnegative slope. -/
def beyond (a b s l : ℕ) : Prop := a < b ∨ 0 < s ∧ (a-b)/s < l

private theorem beyond_iff (a b s l : ℕ) : beyond a b s l ↔ a < b+l*s := by
  unfold beyond
  by_cases h : 0 < s
  · rw [Nat.div_lt_iff_lt_mul h]
    omega
  simp [show s = 0 by omega]

/-- Exact arity threshold, including a possible reversal and a tie. -/
def shorterAt (p a q b l : ℕ) : Prop :=
  if p ≤ q then beyond a b (q-p) l else ¬ beyond b (a+1) (p-q) l

/-- The common cost of local additions cancels. -/
theorem shorterAt_iff (p a q b l : ℕ) :
    shorterAt p a q b l ↔ l*p+a < l*q+b := by
  unfold shorterAt
  split
  next h =>
    rw [beyond_iff,Nat.mul_sub]
    have := Nat.mul_le_mul_left l h
    omega
  next h =>
    rw [beyond_iff,Nat.mul_sub]
    have := Nat.mul_le_mul_left l (le_of_not_ge h)
    omega

namespace RegTree

/-- Fixed depth and per-round depth of a registered conversion. -/
def depthLine (i : RegTree) (input : Bool) (n : ℕ) : RoundCost :=
  let h := Nat.clog 2 n
  match i with
  | carry => if 2 ≤ n then ⟨CSA.levels n + (if input then 5 else 2),2,0⟩ else ⟨0,0,0⟩
  | full | interval =>
    if input then (if n = 0 then ⟨0,0,0⟩ else ⟨2*h+3,2*h+2,0⟩)
    else ⟨2*h,2*h,0⟩

private theorem depth_match (i : RegTree) (n k : ℕ) :
    (i.depthLine true n).Matches k (i.before n k).stages ∧
    (i.depthLine false n).Matches k (i.after n k).stages := by
  cases i <;> simp [depthLine,before,after,RoundCost.Matches,maskDepth,treeDepth,
    addDepth,csaMaskDepth,csaDepth] <;> split_ifs <;> simp
  all_goals first | constructor <;> ring | ring

/-- Depth coefficients of the entire path. -/
def serial (i j : RegTree) (n : ℕ) : RoundCost :=
  let x := i.depthLine true n
  let y := j.depthLine false n
  ⟨x.fixed+y.fixed,x.rate+y.rate,x.saving+y.saving⟩

private theorem serial_match (i j : RegTree) (n k : ℕ) :
    (i.serial j n).Matches k ((i.before n k).stages+(j.after n k).stages) := by
  have a := (i.depth_match n k).1
  have b := (j.depth_match n k).2
  simp only [RoundCost.Matches,serial,Nat.mul_add] at a b ⊢
  omega

/-- Use the operand count as the variable in each additive resource. -/
def beats (i j u v : RegTree) (n k m : ℕ) (f : Budget → ℕ) : Prop :=
  shorterAt (f (i.before n k)) (f (j.after n k))
    (f (u.before n k)) (f (v.after n k)) (m+1)

end RegTree

/-- Compare any two compiled programs. The depth comparison is independent of m. -/
theorem compiled_comparisons (i j u v : RegTree) (n k m : ℕ) :
    let c := i.path j n k m
    let d := u.path v n k m
    (c.size < d.size ↔ i.beats j u v n k m Budget.gates) ∧
    (c.regCount < d.regCount ↔ i.beats j u v n k m Budget.regs) ∧
    (c.randCount < d.randCount ↔ i.beats j u v n k m Budget.words) ∧
    (c.depth regCost < d.depth regCost ↔ (i.serial j n).cheaper (u.serial v n) k) := by
  obtain ⟨_,_,_,a,b,c,d,_⟩ := (compiled_sums i j n k m).1
  obtain ⟨_,_,_,e,f,g,h,_⟩ := (compiled_sums u v n k m).1
  simp only [a,b,c,d,e,f,g,h,RegTree.total,RegTree.beats,shorterAt_iff]
  exact ⟨by omega,trivial,trivial,RoundCost.lt_iff
    (i.serial_match j n k) (u.serial_match v n k)⟩

end Masking.PINIJoined
