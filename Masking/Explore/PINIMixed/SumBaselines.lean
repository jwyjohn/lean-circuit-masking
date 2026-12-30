/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumPaths

/-!
# Chain and balanced reference programs

Use the registered prefix adder at each internal node. Delay each
shorter branch to the same level as its sibling. Both compiled
programs realize the budgets used in the strict comparisons.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix SumRows
namespace Pipeline.SumRows
variable {n k m p l r h u : ℕ}

/-- A tree of p minus one additions with height h and u register waits. -/
abbrev TreeSum (n k : ℕ) (idx : Fin p → Fin m) (h u : ℕ) :=
  Op n k m 1 (fun x _ => ∑ j, x (idx j))
    ((p-1)*addGates n k+u) ((p-1)*addRegs n k+u) ((p-1)*addWords n k) (h*addDepth k)

/-- One new leaf waits for every addition in the shorter chain. -/
theorem triangle (p : ℕ) : (p+1)*p/2 = p*(p-1)/2+p := by
  have e : (p+1)*p = p*(p-1)+2*p := by
    cases p with
    | zero => rfl
    | succ p => rw [Nat.add_sub_cancel]; ring
  omega

/-- The first leaf waits for the sum on the remaining p operands. -/
def serial (n k p : ℕ) (idx : Fin (p+1) → Fin m) :
    TreeSum n k idx p (p*(p-1)/2*n*addDepth k) := by
  induction p with
  | zero =>
    exact (Box.delay n k (idx 0) 0).change (by intro x i; simp [dec])
      (by simp) (by simp) (by simp) (by simp)
  | succ p ih =>
    let left := Box.delay n k (idx 0) (p*addDepth k)
    let right := ih (idx ∘ Fin.succ)
    refine ((left.pair right).seq (adder n k)).change ?_ ?_ ?_ ?_ ?_
    · exact fun x _ => (Fin.sum_univ_succ (fun j => dec x (idx j))).symm
    · rw [Nat.add_sub_cancel,Nat.add_sub_cancel,triangle]; ring
    · rw [Nat.add_sub_cancel,Nat.add_sub_cancel,triangle]; ring
    · simp only [Nat.add_sub_cancel]; ring
    · ring

/-- Delay lines on the shorter leaves of a nearly complete binary tree. -/
def waits (n k p h : ℕ) := (2^h-p)*n*addDepth k

/-- The waits of the short leaves add across siblings. -/
theorem split_wait (n k : ℕ) (hl : Interval.Fits l h) (hr : Interval.Fits r h) :
    waits n k (l+r) (h+1) = waits n k l h + waits n k r h := by
  unfold waits
  rw [← Nat.add_mul,← Nat.add_mul,pow_succ]
  have e : 2^h*2-(l+r) = (2^h-l)+(2^h-r) := by unfold Interval.Fits at *; omega
  rw [e]

/-- Combine two equal-depth subtrees with one registered prefix adder. -/
def node (idx : Fin (l+r) → Fin m) (hl : Interval.Fits l h) (hr : Interval.Fits r h)
    (A : TreeSum n k (idx ∘ Fin.castAdd r) h (waits n k l h))
    (B : TreeSum n k (idx ∘ Fin.natAdd l) h (waits n k r h)) :
    TreeSum n k idx (h+1) (waits n k (l+r) (h+1)) := by
  have e : l+r-1 = (l-1)+(r-1)+1 := by
    have := Nat.two_pow_pos h
    unfold Interval.Fits at *
    omega
  refine ((A.pair B).seq (adder n k)).change ?_ ?_ ?_ ?_ ?_
  · exact fun x _ => (Fin.sum_univ_add (fun j => dec x (idx j))).symm
  · rw [e,split_wait n k hl hr]; ring
  · rw [e,split_wait n k hl hr]; ring
  · rw [e]; ring
  · ring

/-- Split at the midpoint and use one registered adder at each join. -/
def binaryTree (n k h p : ℕ) (idx : Fin p → Fin m) (hp : Interval.Fits p h) :
    TreeSum n k idx h (waits n k p h) := by
  induction h generalizing p with
  | zero =>
    have e : p = 1 := by unfold Interval.Fits at hp; norm_num at hp; omega
    subst p
    exact (Box.delay n k (idx 0) 0).change (by intro x i; simp [dec])
      (by simp [waits]) (by simp [waits]) (by simp) (by simp)
  | succ h ih =>
    by_cases h2 : 2 ≤ p
    · obtain ⟨hl,hr⟩ := Interval.split h2 hp
      have e : p/2+(p-p/2) = p := by omega
      refine Eq.mp (congrArg (fun a => ∀ f : Fin a → Fin m,
        TreeSum n k f (h+1) (waits n k a (h+1))) e) ?_ idx
      intro f
      exact node f hl hr (ih _ _ hl) (ih _ _ hr)
    have e : p = 1 ∧ h = 0 := by
      unfold Interval.Fits at hp
      have := Nat.two_pow_pos (h+1)
      have : h < 1 := by
        by_contra! he
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ h+1 by omega)
        omega
      omega
    obtain ⟨rfl,rfl⟩ := e
    exact (Box.delay n k (idx 0) (addDepth k)).change (by intro x i; simp [dec])
      (by simp [waits]) (by simp [waits]) (by simp) (by simp)

/-- Compiling any such tree preserves its complete resource budget. -/
theorem tree_spec (F : TreeSum n k (id : Fin (m+1) → Fin (m+1)) h u) :
    TotalSpec F.stage.indexedCircuit (xorEncoding n k) (direct n k m h u) := by
  rw [Stage.indexedCircuit_eq]
  refine ⟨F.stage.valid.1,F.stage.valid.2,rfl,?_,F.stage.secure,?_⟩
  · intro x r i
    exact (congrArg xorSum (F.stage.output x r i)).trans (F.correct x r i)
  obtain ⟨g,q,w,d⟩ := F.stage.cost_exact
  exact ⟨g.trans F.gates,q.trans F.regs,w.trans F.words,by rw [d,F.depth]; rfl⟩

end Pipeline.SumRows

/-- One chain of m registered prefix additions with aligned operand inputs. -/
abbrev robustKsChain (n k m : ℕ) : RegisteredTotal n k m :=
  (serial n k m id).stage.indexedCircuit

/-- One balanced sum with the same m registered prefix additions. -/
abbrev robustKsBalanced (n k m : ℕ) : RegisteredTotal n k m :=
  (binaryTree n k (Nat.clog 2 (m+1)) (m+1) id (Interval.fits_clog (by omega))).stage.indexedCircuit

/-- Both reference circuits have the costs and security used in the comparisons. -/
theorem robustKsTotals_spec (n k m : ℕ) :
    TotalSpec (robustKsChain n k m) (xorEncoding n k) (chain n k m) ∧
    TotalSpec (robustKsBalanced n k m) (xorEncoding n k) (balanced n k m) :=
  ⟨tree_spec (serial n k m id),tree_spec (binaryTree n k _ (m+1) id (Interval.fits_clog (by omega)))⟩

end Masking.PINIMixed
