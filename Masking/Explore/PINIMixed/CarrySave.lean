/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalTree
public import Masking.Explore.RandomFreeB2A.WordValues

/-!
# Carry-save arithmetic on Boolean sharings

One product of two differences gives the carry word. The parity and
the third operand wait two stages for that product.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.CSA

open Prefix
variable {n k m a b c d e f g : ℕ}

open RandomFreeB2A

private theorem splitWord (x y : BitVec k) : x = (x &&& ~~~y) + (x &&& y) := by
  rw [add_eq_xor_of_disjoint]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,BitVec.getLsbD_zero,
      hi,decide_true,Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem sum_pair (x y : BitVec k) :
    x + y = (x ^^^ y) + ((x &&& y) + (x &&& y)) := by
  have h : x ^^^ y = (x &&& ~~~y) + (y &&& ~~~x) := by
    rw [add_eq_xor_of_disjoint]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,BitVec.getLsbD_zero,
        hi,decide_true,Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [h]
  calc
    _ = _ := congrArg₂ (· + ·) (splitWord x y) (splitWord y x)
    _ = _ := by rw [BitVec.and_comm y x]; ac_rfl

/-- Append a third output to two outputs at the same depth. -/
def triple {v : Data n k (Fin m) → Fin 2 → BitVec k}
    {w : Data n k (Fin m) → Fin 1 → BitVec k}
    (A : Box n k m 2 v a b c d) (B : Box n k m 1 w e f g d) :
    Box n k m 3 (fun x => ![v x 0,v x 1,w x 0]) (a+e) (b+f) (c+g) d := by
  let sel : Fin 3 → Fin 2 ⊕ Fin 1 := ![.inl 0,.inl 1,.inr 0]
  refine ⟨A.stage.fork B.stage sel (A.depth.trans B.depth.symm),?_,
    congrArg₂ (· + ·) A.gates B.gates,congrArg₂ (· + ·) A.regs B.regs,
    congrArg₂ (· + ·) A.words B.words,A.depth⟩
  intro x u i
  let z := splitTape A.stage.r B.stage.r u
  fin_cases i
  · exact A.correct x z.1 0
  · exact A.correct x z.1 1
  · exact B.correct x z.2 0

/-- Parity and shifted majority of the three words. -/
def reduce (x : Fin 3 → BitVec k) : Fin 2 → BitVec k :=
  ![x 0 ^^^ x 1 ^^^ x 2,(((x 0 ^^^ x 2) &&& (x 1 ^^^ x 2)) ^^^ x 2) <<< 1]

/-- The two output words have the same sum modulo the word modulus as the inputs. -/
theorem reduce_sum (x : Fin 3 → BitVec k) :
    reduce x 0 + reduce x 1 = x 0 + x 1 + x 2 := by
  have h : (((x 0 ^^^ x 2) &&& (x 1 ^^^ x 2)) ^^^ x 2) =
      (x 0 &&& x 1) + ((x 0 ^^^ x 1) &&& x 2) := by
    rw [add_eq_xor_of_disjoint]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_zero]
      cases (x 0).getLsbD i <;> cases (x 1).getLsbD i <;> cases (x 2).getLsbD i <;> rfl
  simp only [reduce,Matrix.cons_val_zero,Matrix.cons_val_one,h,shiftLeft_one_eq_add]
  rw [sum_pair (x 0) (x 1),add_right_comm (x 0 ^^^ x 1),sum_pair (x 0 ^^^ x 1) (x 2)]
  ac_rfl

/-- Compress three Boolean sharings into two. The declared depth is two.
The emitted circuit has depth two for n positive and zero for n zero. -/
def compress (n k : ℕ) :
    Op n k 3 2 reduce (gates n + 10*n) (regs n + 4*n) (Product.pairs n) 2 := by
  let diff := fun i j : Fin 3 => (Box.select n k i j).seq (Box.xor n k)
  let last := Box.delay n k (2 : Fin 3) 0
  let parity := (((diff 0 1).pair last).seq (Box.xor n k)).seq (Box.delay n k (0 : Fin 1) 2)
  let prod := ((diff 0 2).pair (diff 1 2)).seq (Box.product n k)
  let maj := (prod.pair (Box.delay n k (2 : Fin 3) 2)).seq (Box.xor n k)
  let carry := maj.seq (Box.shift n k (0 : Fin 1) 1)
  exact (parity.pair carry).change (fun _ _ => rfl) (by unfold gates; ring)
    (by unfold regs; ring) (by omega) rfl

/-- Keep each share on its own index in a two-element interval. -/
def two (k : ℕ) (i : Fin m) :=
  (Tree.leaf k i (0 : Fin 2)).pair (Tree.leaf k i 1)

/-- Compress the three singleton inputs of a three-element interval. -/
def three (k : ℕ) (i : Fin m) :=
  (triple ((Tree.leaf k i (0 : Fin 3)).pair (Tree.leaf k i 1))
    (Tree.leaf k i 2)).seq (compress 3 k)

/-- The compressor can run on an interval with all its inputs requested. -/
theorem compress_refl (n k : ℕ) : (compress n k).stage.Reflexive := by
  unfold compress Box.change
  dsimp only
  repeat' first
    | apply Stage.fork_refl
    | apply Stage.seq_refl
    | exact Product.model_refl _ _
    | exact fun _ _ _ => trivial
    | rfl

end Masking.PINIMixed.Pipeline.CSA
