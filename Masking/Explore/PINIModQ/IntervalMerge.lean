/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredCosts
public import Masking.Explore.PINIMixed.IntervalBounds

/-!
# A registered modular merge on disjoint intervals

The two operands of the initial addition occupy disjoint rows. The
second addition takes a public constant. The selector uses the high
bit of the difference and the delayed sum.
-/

@[expose] public section

namespace Masking.PINIModQ.RegInterval
open PINIMixed PINIMixed.Pipeline Prefix

variable {n k l r : ℕ}

/-- Gate cost per merge, including the local zero wires and registers. -/
def gateStep (k n : ℕ) := (36 * ksRounds k + 9) * n^2 + 11*n

/-- Register cost per merge, including the two delay lines. -/
def regStep (k n : ℕ) := (16 * ksRounds k + 4) * n^2 + (6 * ksRounds k + 5)*n

/-- Tape words per merge, one per unordered pair in each product. -/
def wordStep (k n : ℕ) := RegSum.words n k

private theorem both {a b c d e f g m : ℕ} {v w : Data n k (Fin m) → Fin 1 → BitVec k}
    {A : Box n k m 1 v a b c d} {B : Box n k m 1 w e f g d}
    (ha : A.stage.Reflexive) (hb : B.stage.Reflexive) : (A.pair B).stage.Reflexive :=
  Stage.fork_refl (eq := A.depth.trans B.depth.symm) ha hb

/-- An ordinary prefix adder can also run inside an interval with saturated requests. -/
theorem adder_refl (n k : ℕ) : (adder n k).stage.Reflexive := by
  have shift (i : Fin 2) (m : ℕ) : (shifted n k i m).stage.Reflexive :=
    Stage.seq_refl (both (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (Product.model_refl _ _)
  have gen (m : ℕ) : (generate n k m).stage.Reflexive :=
    Stage.seq_refl (both (fun _ _ _ => trivial) (shift 1 m)) (fun _ _ _ => trivial)
  have steps (m : ℕ) : (loop n k m).stage.Reflexive := by
    induction m with
    | zero => exact fun _ _ _ => trivial
    | succ m ih => exact Stage.seq_refl ih (both (shift 0 m) (gen m))
  have start : (initial n k).stage.Reflexive :=
    both (Stage.seq_refl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (Product.model_refl _ _)
  unfold adder
  exact Stage.seq_refl start (Stage.seq_refl (both (fun _ _ _ => trivial)
    (Stage.seq_refl (Stage.seq_refl (steps _) (gen _)) (fun _ _ _ => trivial)))
    (fun _ _ _ => trivial))

/-- Retain a sum while forming its difference with the public modulus. -/
def subtract (n k q : ℕ) (hn : 0 < n) :
    Op n k 1 2 (fun x => ![x 0, x 0 - BitVec.ofNat k q])
      (n*addDepth k + (3*n + addGates n k)) (n*addDepth k + addRegs n k)
      (addWords n k) (addDepth k) := by
  let d := ((Box.delay n k (0 : Fin 1) 0).pair
    (RegSum.constant n k (-BitVec.ofNat k q))).seq (adder n k)
  refine ((Box.delay n k (0 : Fin 1) (0 + addDepth k)).pair d).change ?_
    (by ring) (by ring) (by omega) (by omega)
  intro x i
  simp only [ite_eq_right hn.ne', sub_eq_add_neg, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Apply a disjoint prefix addition, a public subtraction and the sign selector. -/
def merge (k q l r : ℕ) (hn : 2 ≤ l+r) :
    Box (l+r) k 1 1 (fun x _ =>
      conditionalSub q (Merge.halves l r x 0 + Merge.halves l r x 1))
      (gateStep k (l+r)) (regStep k (l+r)) (wordStep k (l+r)) (RegSum.depth k) := by
  let a := (Merge.add k l r hn).seq (subtract (l+r) k q (by omega))
  refine (a.seq (RegSum.choose (l+r) k)).change (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · apply Nat.add_right_cancel (m := 4*(l+r))
    calc
      _ = RegSum.size (l+r) k := by rw [RegSum.size, ← (Merge.savings (l+r) k).1]; ring
      _ = _ := by rw [(RegSum.polynomial (l+r) k).1,gateStep]; ring
  · apply Nat.add_right_cancel (m := 2*(l+r))
    calc
      _ = RegSum.registers (l+r) k := by
        rw [RegSum.registers, ← (Merge.savings (l+r) k).2]; ring
      _ = _ := by rw [(RegSum.polynomial (l+r) k).2,regStep]; ring
  · unfold wordStep RegSum.words Merge.words addWords
    ring
  · unfold RegSum.depth
    omega

/-- Equal inputs and equal tapes meet every probe condition of this merge. -/
theorem merge_refl (q : ℕ) (hn : 2 ≤ l+r) : (merge k q l r hn).stage.Reflexive := by
  have sub : (subtract (l+r) k q (by omega)).stage.Reflexive :=
    both (fun _ _ _ => trivial)
      (Stage.seq_refl (both (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (adder_refl _ _))
  have sel : (RegSum.choose (l+r) k).stage.Reflexive :=
    Stage.seq_refl (both (fun _ _ _ => trivial)
      (Stage.seq_refl (both (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (Product.model_refl _ _))) (fun _ _ _ => trivial)
  exact Stage.seq_refl (Stage.seq_refl (Merge.add_refl hn) sub) sel

end Masking.PINIModQ.RegInterval
