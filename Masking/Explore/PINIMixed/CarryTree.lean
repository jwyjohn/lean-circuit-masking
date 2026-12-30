/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryMerge

/-!
# A carry-save tree on consecutive share indices

The tree stops at two or three inputs. We express costs with the ordinary
binary tree sum. A three-input leaf includes a virtual two-input node
in that sum, so its local gate increment is 105 minus 2.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.CSA
open PINIConv.Rec (treeSum treeSum_leaf treeSum_split)
open Prefix
variable {n k m l r a b c d : ℕ}

/-- Both rows of the shorter child wait for the longer child. -/
def wait (n : ℕ) := 2*(n/2)*(levels (n-n/2) - levels (n/2))

/-- Gate increment in the balanced tree sum. -/
def gateStep (n : ℕ) :=
  if n = 2 then 2 else if n = 3 then 103 else wait n + 2*gates n + 24*n

/-- Register increment in the balanced tree sum. -/
def regStep (n : ℕ) :=
  if n = 2 then 0 else if n = 3 then 45 else wait n + 2*regs n + 10*n

/-- Random word increment in the balanced tree sum. -/
def wordStep (n : ℕ) :=
  if n = 2 then 0 else if n = 3 then 3 else 2*Product.pairs n

/-- A certified pair of rows whose decoded words sum to the input. -/
structure Rows (n k : ℕ) (i : Fin m) (g q w h : ℕ) where
  /-- Compiled stage with two output sharings. -/
  stage : Stage n k (Fin m) (Fin 2)
  /-- The sum invariant applies to every tape. -/
  correct : ∀ x t, dec (stage.run x t) 0 + dec (stage.run x t) 1 = ∑ j, x i j
  /-- The stage also supports saturated requests inside a larger interval. -/
  refl : stage.Reflexive
  /-- Gate count including the registers. -/
  size : stage.g = g
  /-- Register count. -/
  count : stage.q = q
  /-- Number of fresh words. -/
  words : stage.r = w
  /-- Depth of both output rows. -/
  depth : stage.d = h

/-- Counts and depth of the entire reduction on an interval. -/
abbrev TreeRows (n k : ℕ) (i : Fin m) :=
  Rows n k i (treeSum gateStep n) (treeSum regStep n) (treeSum wordStep n) (levels n)

/-- A pair of singleton sharings needs no products. -/
def baseTwo (k : ℕ) (i : Fin m) : TreeRows 2 k i := by
  let A := two k i
  refine ⟨A.stage,?_,?_,A.gates.trans ?_,A.regs.trans ?_,A.words.trans ?_,A.depth.trans ?_⟩
  · intro x t
    unfold dec
    rw [A.correct,A.correct,Fin.sum_univ_two]
    rfl
  · apply Stage.fork_refl <;> first | rfl | exact fun _ _ _ => trivial
  all_goals try decide
  all_goals
    simp only [treeSum_split _ (by decide : 2 ≤ 2),treeSum_leaf _ (by decide : 1 < 2),
      show 2/2 = 1 by decide,show 2-1 = 1 by decide]
    decide

/-- A single compressor suffices for three singleton sharings. -/
def baseThree (k : ℕ) (i : Fin m) : TreeRows 3 k i := by
  let A := three k i
  refine ⟨A.stage,?_,?_,A.gates.trans ?_,A.regs.trans ?_,A.words.trans ?_,A.depth.trans ?_⟩
  · intro x t
    unfold dec
    rw [A.correct,A.correct,reduce_sum,Fin.sum_univ_succ,Fin.sum_univ_two,← add_assoc]
    rfl
  · apply Stage.seq_refl _ (compress_refl 3 k)
    repeat' first | apply Stage.fork_refl | exact fun _ _ _ => trivial | rfl
  all_goals try decide
  all_goals
    simp only [treeSum_split _ (by decide : 2 ≤ 3),treeSum_split _ (by decide : 2 ≤ 2),
      treeSum_leaf _ (by decide : 1 < 2),show 2/2 = 1 by decide,show 2-1 = 1 by decide,
      show 3-1 = 2 by decide]
    decide

/-- Delay both output rows by the same number of register stages. -/
def Rows.delay {i : Fin m} (P : Rows n k i a b c d) (t : ℕ) :
    Rows n k i (a+2*n*t) (b+2*n*t) c (d+t) := by
  let D := (Box.delay n k (0 : Fin 2) t).pair (Box.delay n k 1 t)
  refine ⟨P.stage.seq D.stage,?_,?_,?_,?_,?_,congrArg₂ (· + ·) P.depth D.depth⟩
  · intro x u
    let z := splitTape P.stage.r D.stage.r u
    exact (congrArg₂ (· + ·) (D.correct (P.stage.run x z.1) z.2 0)
      (D.correct (P.stage.run x z.1) z.2 1)).trans (P.correct x z.1)
  · apply Stage.seq_refl P.refl
    apply Stage.fork_refl <;> first | rfl | exact fun _ _ _ => trivial
  · exact (congrArg₂ (· + ·) P.size D.gates).trans (by ring)
  · exact (congrArg₂ (· + ·) P.count D.regs).trans (by ring)
  · exact congrArg₂ (· + ·) P.words D.words

/-- The four inputs at a merge represent the two child sums. -/
theorem join_sum {i : Fin m} {e f g h : ℕ}
    (L : Rows l k i a b c d) (R : Rows r k i e f g h) (eq : L.stage.d = R.stage.d)
    (x : Data (l+r) k (Fin m)) (t : Tape k (L.stage.r + R.stage.r)) :
    let A := L.stage.adjacent R.stage L.refl R.refl eq
    let y := parts l r (A.run x t)
    reduceFour y 0 + reduceFour y 1 = ∑ j, x i j := by
  let z := splitTape L.stage.r R.stage.r t
  dsimp only
  rw [four_sum,Fin.sum_univ_add]
  simp only [parts,Merge.halves,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Stage.adjacent,Stage.adjacentModel,Fin.append_left,Fin.append_right]
  exact congrArg₂ (· + ·)
    (L.correct (Stage.restrict (Fin.castAdd r) x) z.1)
    (R.correct (Stage.restrict (Fin.natAdd l) x) z.2)

/-- Align two subtrees, place them in parallel and join their four rows. -/
def join {i : Fin m} (hn : 4 ≤ l+r) (he : l = (l+r)/2)
    (P : TreeRows l k i) (R : TreeRows r k i) : TreeRows (l+r) k i := by
  let L := P.delay (levels r - levels l)
  have eq : L.stage.d = R.stage.d := by
    rw [L.depth,R.depth,Nat.add_sub_of_le (levels_mono (by omega : l ≤ r))]
  let A := L.stage.adjacent R.stage L.refl R.refl eq
  let B := merge l r k
  refine ⟨A.seq B.stage,?_,Stage.seq_refl (Stage.adjacent_refl _ _ L.refl R.refl eq)
    (merge_refl _ _ _),?_,?_,?_,?_⟩
  · intro x u
    let z := splitTape A.r B.stage.r u
    exact (congrArg₂ (· + ·) (B.correct (A.run x z.1) z.2 0)
      (B.correct (A.run x z.1) z.2 1)).trans (join_sum L R eq x z.1)
  · change L.stage.g + R.stage.g + B.stage.g = _
    rw [L.size,R.size,B.gates,treeSum_split _ (by omega : 2 ≤ l+r),← he,
      Nat.add_sub_cancel_left,gateStep.eq_def (l+r),ite_eq_right (by omega),ite_eq_right (by omega),
      wait,← he,Nat.add_sub_cancel_left]
    omega
  · change L.stage.q + R.stage.q + B.stage.q = _
    rw [L.count,R.count,B.regs,treeSum_split _ (by omega : 2 ≤ l+r),← he,
      Nat.add_sub_cancel_left,regStep.eq_def (l+r),ite_eq_right (by omega),ite_eq_right (by omega),
      wait,← he,Nat.add_sub_cancel_left]
    omega
  · change L.stage.r + R.stage.r + B.stage.r = _
    rw [L.words,R.words,B.words,treeSum_split _ (by omega : 2 ≤ l+r),← he,
      Nat.add_sub_cancel_left,wordStep.eq_def (l+r),ite_eq_right (by omega),ite_eq_right (by omega)]
  · change L.stage.d + B.stage.d = _
    rw [eq,R.depth,B.depth,levels_split hn,← he,Nat.add_sub_cancel_left]

/-- Reduce any nontrivial interval to two Boolean rows. -/
def build (k : ℕ) (i : Fin m) (n : ℕ) (hn : 2 ≤ n) : TreeRows n k i := by
  by_cases h : 4 ≤ n
  · have e : n/2 + (n-n/2) = n := by omega
    exact e ▸ join (by omega) (by omega) (build k i (n/2) (by omega))
      (build k i (n-n/2) (by omega))
  interval_cases n
  · exact baseTwo k i
  · exact baseThree k i
termination_by n
decreasing_by all_goals omega

end Masking.PINIMixed.Pipeline.CSA
