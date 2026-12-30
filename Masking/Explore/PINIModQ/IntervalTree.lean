/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.IntervalMerge
public import Masking.Explore.PINIModQ.RegisteredA2B

/-!
# Arithmetic residues on adjacent share intervals

The Boolean value of each subtree is a function of its own input list.
The value is independent of its tape even outside the residue domain.
Each short leaf delays only its own share.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline PINIConv.Rec BCZ

variable {n k q h l r : ℕ}

/-- Balanced word evaluation with one conditional subtraction per internal node. -/
def treeValue (q : ℕ) (xs : List (BitVec k)) : BitVec k :=
  if _h : 2 ≤ xs.length then
    conditionalSub q (treeValue q (xs.take (xs.length / 2)) +
      treeValue q (xs.drop (xs.length / 2)))
  else xs.sum
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

/-- For `0 < q`, `2*q ≤ 2^k` and each list entry below `q`, the sign
test at every split gives the canonical sum. -/
theorem treeValue_represents (q : ℕ) (xs : List (BitVec k)) :
    Represents q xs (treeValue q xs) := by
  induction xs using treeValue.induct with
  | case1 xs h a b =>
    rw [treeValue, dite_eq_left h]
    simpa only [List.take_append_drop] using a.append b
  | case2 xs h =>
    rw [treeValue, dite_eq_right h]
    intro _ _ small
    match xs with
    | [] => simp
    | [v] => simp [Nat.mod_eq_of_lt (small v (by simp))]
    | _ :: _ :: _ => simp at h

namespace RegInterval

/-- Delay registers in a block whose leaves must reach height `h`. -/
def wait (n k h : ℕ) := min n (2^h-n) * RegSum.depth k

/-- Sum of all local charges and the delay at short leaves. -/
def count (f : ℕ → ℕ) (n k h : ℕ) := treeSum f n + wait n k h

/-- An interval with a tape coupling for each request, including saturated requests. -/
structure Node (n k q h : ℕ) where
  /-- A single program with exact counts and a value at every input tuple. -/
  box : Box n k 1 1 (fun x _ => treeValue q (List.ofFn (x 0)))
    (count (gateStep k) n k h) (count (regStep k) n k h)
    (treeSum (wordStep k) n) (h * RegSum.depth k)
  /-- Identical executions meet all the stage conditions. -/
  refl : box.stage.Reflexive

/-- A single share passes through zero or one merge delays. -/
def leaf (k q h : ℕ) (hh : h ≤ 1) : Node 1 k q h := by
  let a := Box.delay 1 k (0 : Fin 1) (h * RegSum.depth k)
  have e (f : ℕ → ℕ) : 1 * (h * RegSum.depth k) = count f 1 k h := by
    interval_cases h <;> simp [count, wait, treeSum_leaf _ (by decide : 1 < 2)]
  refine ⟨a.change ?_ (e _) (e _) (treeSum_leaf _ (by decide)).symm rfl,
    fun _ _ _ => trivial⟩
  intro x i
  rw [treeValue, List.length_ofFn, dite_eq_right (by decide), List.sum_ofFn]
  simp [dec, xorSum_succ]

/-- Both children target the same height, so their leaf delays add. -/
theorem charge (f : ℕ → ℕ) (hl : Interval.Fits l h) (hr : Interval.Fits r h)
    (hn : 2 ≤ l+r) (he : l = (l+r)/2) :
    count f l k h + count f r k h + f (l+r) = count f (l+r) k (h+1) := by
  have e : wait (l+r) k (h+1) = wait l k h + wait r k h := by
    unfold wait
    rw [← Nat.add_mul, pow_succ]
    apply congrArg (· * RegSum.depth k)
    unfold Interval.Fits at hl hr
    omega
  unfold count
  rw [treeSum_split f hn, ← he, Nat.add_sub_cancel_left, e]
  omega

/-- Splitting the concatenated result recovers both subtree values on every tape. -/
theorem join_value (L : Node l k q h) (R : Node r k q h)
    (hn : 2 ≤ l+r) (he : l = (l+r)/2)
    (x : Data (l+r) k (Fin 1)) (a : Tape k (L.box.stage.r + R.box.stage.r)) :
    let A := L.box.stage.adjacent R.box.stage L.refl R.refl (L.box.depth.trans R.box.depth.symm)
    conditionalSub q (Merge.halves l r (A.run x a) 0 + Merge.halves l r (A.run x a) 1) =
      treeValue q (List.ofFn (x 0)) := by
  let t := splitTape L.box.stage.r R.box.stage.r a
  rw [treeValue, List.length_ofFn, dite_eq_left hn, ← he, List.ofFn_add]
  simp only [Merge.halves, Matrix.cons_val_zero, Matrix.cons_val_one,
    Stage.adjacent, Stage.adjacentModel, Fin.append_left, Fin.append_right,
    List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  exact congrArg (conditionalSub q) (congrArg₂ (· + ·)
    (L.box.correct (Stage.restrict (Fin.castAdd r) x) t.1 0)
    (R.box.correct (Stage.restrict (Fin.natAdd l) x) t.2 0))

/-- Concatenate two adjacent blocks and apply a single modular merge. -/
def join (hl : Interval.Fits l h) (hr : Interval.Fits r h) (hn : 2 ≤ l+r)
    (he : l = (l+r)/2) (L : Node l k q h) (R : Node r k q h)
    (B : Box (l+r) k 1 1 (fun x _ =>
      conditionalSub q (Merge.halves l r x 0 + Merge.halves l r x 1))
      (gateStep k (l+r)) (regStep k (l+r)) (wordStep k (l+r)) (RegSum.depth k))
    (hb : B.stage.Reflexive) : Node (l+r) k q (h+1) := by
  let A := L.box.stage.adjacent R.box.stage L.refl R.refl (L.box.depth.trans R.box.depth.symm)
  refine ⟨⟨A.seq B.stage, ?_, ?_, ?_, ?_, ?_⟩,
    Stage.seq_refl (Stage.adjacent_refl _ _ L.refl R.refl
      (L.box.depth.trans R.box.depth.symm)) hb⟩
  · intro x a i
    let t := splitTape A.r B.stage.r a
    exact (B.correct (A.run x t.1) t.2 i).trans (join_value L R hn he x t.1)
  · change L.box.stage.g + R.box.stage.g + B.stage.g = _
    rw [L.box.gates, R.box.gates, B.gates, charge _ hl hr hn he]
  · change L.box.stage.q + R.box.stage.q + B.stage.q = _
    rw [L.box.regs, R.box.regs, B.regs, charge _ hl hr hn he]
  · change L.box.stage.r + R.box.stage.r + B.stage.r = _
    rw [L.box.words, R.box.words, B.words, treeSum_split _ hn, ← he, Nat.add_sub_cancel_left]
  · change L.box.stage.d + B.stage.d = _
    rw [L.box.depth, B.depth, Nat.succ_mul]

/-- A nonempty balanced subtree at a prescribed height. -/
def build (k q h n : ℕ) (e : Interval.Fits n h) : Node n k q h := by
  induction h generalizing n with
  | zero =>
    have hn : n = 1 := by unfold Interval.Fits at e; norm_num at e; omega
    subst n
    exact leaf k q 0 (by decide)
  | succ h ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨hl,hr⟩ := Interval.split hn e
      have eq : n/2 + (n - n/2) = n := by omega
      have h2 : 2 ≤ n/2 + (n - n/2) := by omega
      exact eq ▸ join hl hr h2 (by omega) (ih _ hl) (ih _ hr)
        (merge k q _ _ h2) (merge_refl q h2)
    unfold Interval.Fits at e
    have := Nat.lt_two_pow_self (n := h+1)
    have hn' : n = 1 := by omega
    subst n
    exact leaf k q _ (by omega)

/-- The root has minimum balanced height and admits the empty sharing. -/
@[irreducible] def root (n k q : ℕ) : Node n k q (Nat.clog 2 n) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨(Box.delay 0 k (0 : Fin 1) 0).change ?_ ?_ ?_ ?_ ?_, fun _ _ _ => trivial⟩
    · intro x i
      rw [treeValue]
      simp [dec]
    all_goals simp [count, wait, treeSum_leaf _ (by decide : 0 < 2)]
  exact build k q _ n (Interval.fits_clog (by omega))

end RegInterval

/-- A registered arithmetic to Boolean conversion on adjacent residue shares. -/
abbrev robustRecA2BQ (n k q : ℕ) : RegisteredConversion n k :=
  (RegInterval.root n k q).box.stage.indexedCircuit

end Masking.PINIModQ
