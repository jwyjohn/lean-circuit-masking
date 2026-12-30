/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.DisjointMerge
public import Masking.Explore.PINIMixed.TreeConversion
public import Masking.Explore.PINIConv.RecCost

/-!
# Balanced arithmetic sums on adjacent intervals

Each subtree uses precisely the indices of its input. A singleton
at the penultimate level delays its one wire by one merge latency.
The program has no refresh between merges.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Interval
open Prefix PINIConv.Rec

variable {n k m l r h : ℕ}

/-- Count registers for the short leaves. The empty tree needs no delay. -/
def waitCost (n k h : ℕ) := min n (2^h-n) * addDepth k

/-- Sum a local gate or register count and add the leaf delays. -/
def count (f : ℕ → ℕ) (n k h : ℕ) := treeSum f n + waitCost n k h

/-- The input count fits between the last two complete levels. -/
def Fits (n h : ℕ) : Prop := 2^h ≤ 2*n ∧ n ≤ 2^h

/-- A nonempty input fits at its ceiling logarithm. -/
theorem fits_clog (hn : 0 < n) : Fits n (Nat.clog 2 n) := by
  refine ⟨?_,Nat.le_pow_clog (by decide) _⟩
  by_cases h1 : n = 1
  · simp [h1]
  have e := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  rw [Nat.pred_eq_sub_one] at e
  have pos := Nat.clog_pos (b := 2) (by decide) (show 1 < n by omega)
  calc
    _ = 2 ^ (Nat.clog 2 n - 1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
    _ ≤ _ := by omega

/-- The delay count is additive when both children have the same target depth. -/
theorem wait_join (hl : Fits l h) (hr : Fits r h) :
    waitCost (l+r) k (h+1) = waitCost l k h + waitCost r k h := by
  unfold waitCost
  unfold Fits at hl hr
  rw [← Nat.add_mul,pow_succ]
  congr 1
  omega

/-- The subtree specification includes the coupling for saturated requests. -/
structure Plan (n k : ℕ) (i : Fin m) (h : ℕ) where
  /-- The arithmetic sum as a Boolean sharing on the same interval. -/
  box : Box n k m 1 (fun x _ => ∑ j, x i j)
    (count (Merge.gates k) n k h) (count (Merge.regs k) n k h)
    (treeSum (Merge.words k) n) (h*addDepth k)
  /-- The identity tape permutation suffices for identical inputs. -/
  refl : box.stage.Reflexive

/-- A single share has the same value under both decoders. -/
def leaf (k : ℕ) (i : Fin m) (h : ℕ) (hh : h ≤ 1) : Plan 1 k i h := by
  let t := Box.delay 1 k i (h*addDepth k)
  have e (f : ℕ → ℕ) : 1 * (h*addDepth k) = count f 1 k h := by
    interval_cases h <;> simp [count,waitCost,treeSum_leaf _ (show 1 < 2 by decide)]
  refine ⟨t.change ?_ (e _) (e _) (treeSum_leaf _ (by decide)).symm rfl,
    fun _ _ _ => trivial⟩
  intro x j
  simp [dec,xorSum_succ]

/-- An internal node adds the merge cost to its two child counts. -/
theorem join_count (f : ℕ → ℕ) (hl : Fits l h) (hr : Fits r h)
    (hn : 2 ≤ l+r) (he : l = (l+r)/2) :
    count f l k h + count f r k h + f (l+r) = count f (l+r) k (h+1) := by
  unfold count
  rw [treeSum_split f hn,← he,Nat.add_sub_cancel_left,wait_join hl hr]
  omega

/-- The two interval values are the arithmetic sums of the two subtrees. -/
theorem join_value {i : Fin m} (L : Plan l k i h) (R : Plan r k i h)
    (x : Data (l+r) k (Fin m)) (a : Tape k (L.box.stage.r + R.box.stage.r)) :
    let A := L.box.stage.adjacent R.box.stage L.refl R.refl (L.box.depth.trans R.box.depth.symm)
    Merge.halves l r (A.run x a) 0 + Merge.halves l r (A.run x a) 1 = ∑ j, x i j := by
  let t := splitTape L.box.stage.r R.box.stage.r a
  rw [Fin.sum_univ_add]
  simp only [Merge.halves,Matrix.cons_val_zero,Matrix.cons_val_one,
    Stage.adjacent,Stage.adjacentModel,Fin.append_left,Fin.append_right]
  exact congrArg₂ (· + ·)
    (L.box.correct (Stage.restrict (Fin.castAdd r) x) t.1 0)
    (R.box.correct (Stage.restrict (Fin.natAdd l) x) t.2 0)

/-- Run both children on their own intervals and add their Boolean results. -/
def join {i : Fin m} (hl : Fits l h) (hr : Fits r h) (hn : 2 ≤ l+r)
    (he : l = (l+r)/2) (L : Plan l k i h) (R : Plan r k i h)
    (B : Box (l+r) k 1 1 (fun x _ => Merge.halves l r x 0 + Merge.halves l r x 1)
      (Merge.gates k (l+r)) (Merge.regs k (l+r)) (Merge.words k (l+r)) (addDepth k))
    (hb : B.stage.Reflexive) : Plan (l+r) k i (h+1) := by
  let A := L.box.stage.adjacent R.box.stage L.refl R.refl (L.box.depth.trans R.box.depth.symm)
  refine ⟨⟨A.seq B.stage,?_,?_,?_,?_,?_⟩,
    Stage.seq_refl (Stage.adjacent_refl _ _ L.refl R.refl
      (L.box.depth.trans R.box.depth.symm)) hb⟩
  · intro x a j
    let z := splitTape A.r B.stage.r a
    exact (B.correct (A.run x z.1) z.2 j).trans (join_value L R x z.1)
  · change L.box.stage.g + R.box.stage.g + B.stage.g = _
    rw [L.box.gates,R.box.gates,B.gates,join_count _ hl hr hn he]
  · change L.box.stage.q + R.box.stage.q + B.stage.q = _
    rw [L.box.regs,R.box.regs,B.regs,join_count _ hl hr hn he]
  · change L.box.stage.r + R.box.stage.r + B.stage.r = _
    rw [L.box.words,R.box.words,B.words,treeSum_split _ hn,← he,Nat.add_sub_cancel_left]
  · change L.box.stage.d + B.stage.d = _
    rw [L.box.depth,B.depth,Nat.succ_mul]

/-- The two halves fit at one lower height. -/
theorem split (hn : 2 ≤ n) (e : Fits n (h+1)) :
    Fits (n/2) h ∧ Fits (n-n/2) h := by
  unfold Fits at *
  rw [pow_succ] at e
  cases h with
  | zero => norm_num at *; omega
  | succ h => rw [pow_succ] at *; omega

/-- Every nonempty block has a balanced layout at the specified height. -/
def build (k : ℕ) (i : Fin m) (h n : ℕ) (e : Fits n h) : Plan n k i h := by
  induction h generalizing n with
  | zero =>
    have hn : n = 1 := by unfold Fits at e; norm_num at e; omega
    subst n
    exact leaf k i 0 (by decide)
  | succ h ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨hl,hr⟩ := split hn e
      have eq : n/2 + (n-n/2) = n := by omega
      have h2 : 2 ≤ n/2 + (n-n/2) := by omega
      exact eq ▸ join hl hr h2 (by omega) (ih _ hl) (ih _ hr)
        (Merge.add k _ _ h2) (Merge.add_refl h2)
    unfold Fits at e
    have pos := Nat.two_pow_pos (h+1)
    have h1 : n = 1 := by omega
    subst n
    apply leaf
    by_contra! h2
    have := Nat.pow_le_pow_right (n := 2) (by decide) h2
    omega

/-- Conversion of a selected arithmetic input. Zero shares use the empty program. -/
@[irreducible] def convert (n k : ℕ) (i : Fin m) : Plan n k i (Nat.clog 2 n) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨(Box.delay 0 k i 0).change (by intro x j; simp [dec]) ?_ ?_ ?_ ?_,
      fun _ _ _ => trivial⟩ <;>
      simp [count,waitCost,treeSum_leaf _ (show 0 < 2 by decide)]
  exact build k i _ n (fits_clog (by omega))

end Masking.PINIMixed.Pipeline.Interval
