/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Rows
import Masking.Explore.PINILimits.SmallUpper
import Masking.Explore.PINIConv.EvenA2B
import Masking.Explore.PINIConv.Price

/-!
# Row budgets on two-share A2B programs

The second addition in `fifteen` needs two Boolean questions. This holds
even when the tape can vary with the second input. The last guards count
arithmetic gates on the indicated programs by compiled evaluation.
-/

namespace MaskingTest.Review.P1c

open Masking Masking.PINILimits Masking.PINIConv Masking.A2BCostAlt Cslib.Circuits

private theorem noArithmetic {k n g B : ℕ} {p : Program (wordSignature k) n g}
    (x : BitVec k → BitVec k → Fin n → BitVec k) (h : countOps p arithmetic = 0) :
    RowBudget B x p := by
  induction p with
  | empty => trivial
  | gate p l ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at h
    exact ⟨ih h.1, fun ha => by simp [ha] at h⟩

/-- Without arithmetic gates the row condition holds for every budget. -/
theorem budget_of_no_arithmetic {k : ℕ} (c : A2BCircuit k)
    (h : c.countOps arithmetic = 0) (B : ℕ) : HasRowBudget c B :=
  ⟨fun _ _ => 0, noArithmetic _ h⟩

example (k : ℕ) : IsSecureA2B (fast k) ∧ HasRowBudget (fast k) 1 :=
  ⟨(fast_spec k).1, budget_of_no_arithmetic _ (fast_no_arithmetic k) 1⟩

example (k : ℕ) : IsSecureA2B (reuse k) ∧ HasRowBudget (reuse k) 1 :=
  ⟨(reuse_spec k).1, budget_of_no_arithmetic _ (reuse_spec k).2.2.2.1 1⟩

example : IsPINI ((goubinA2BOneRand 3).toGadget (wordInterp 3)) 1 ∧
    HasRowBudget (goubinA2BOneRand 3) 1 :=
  ⟨goubinA2BOneRand_isPINI 3 1, budget_of_no_arithmetic _ (by decide +kernel) 1⟩

private theorem appendBudget {k n N g G : ℕ} (q : Program (wordSignature k) N G)
    (inp : Fin n → Wire N G) (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin N → BitVec k)
    (ha : countOps p arithmetic = 0) (h : RowBudget 1 x q) :
    RowBudget 1 x (appendProgram q inp p) := by
  induction p with
  | empty => exact h
  | gate p l ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at ha
    rw [appendProgram, RowBudget]
    refine ⟨ih ha.1, fun e => ?_⟩
    change arithmetic l.op = true at e
    simp [e] at ha

/-- An arithmetic refresh before a program without arithmetic needs one question per bit. -/
theorem budget_refresh {k : ℕ} (c : A2BCircuit k) (ha : c.countOps arithmetic = 0) :
    HasRowBudget (seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k)) 1 := by
  refine ⟨fun _ _ => 0, ?_⟩
  refine appendBudget _ _ c.program _ ha ?_
  refine ⟨⟨trivial, fun _ i => ?_⟩, fun _ i => ?_⟩
  · exact ⟨{fun x => x.getLsbD i}, by simp, fun a a' b he =>
      show (a + 0).getLsbD i = (a' + 0).getLsbD i by
        simpa using he _ (Finset.mem_singleton_self _)⟩
  · refine ⟨∅, by simp, fun a a' b _ => ?_⟩
    change (b - 0).getLsbD i = (b - 0).getLsbD i
    rfl

example : HasRowBudget (logA2B 3) 1 := budget_refresh (ksA2B 3) (by decide +kernel)

example (k : ℕ) : HasRowBudget
    (seqCircuit (reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)) 1 :=
  budget_refresh _ (reuse_spec k).2.2.2.1

private abbrev W := BitVec 3

private def secondAdd (a b r : W) : W :=
  b + (((a &&& (b ^^^ r)) ^^^ (r &&& ~~~a)) <<< 1)

private def row (s t : W) (a : BitVec 2) :=
  ((secondAdd (a.setWidth 3) 2 s).getLsbD 2, (secondAdd (a.setWidth 3) 3 t).getLsbD 2)

private theorem separate : ∀ s t, Function.Injective (row s t) := by
  unfold Function.Injective
  decide +kernel

/-- Bit two of the second addition distinguishes four rows for every tape choice. -/
theorem fifteen_budget_lower {B : ℕ} (h : HasRowBudget fifteen B) : 2 ≤ B := by
  obtain ⟨r, h⟩ := h
  change W → Fin 1 → W at r
  obtain ⟨S, hS, he⟩ := h.1.1.1.1.1.1.2 rfl 2
  have eq (a a' b : W) (ha : SameAnswers S a a') :
      (secondAdd a b (r b 0)).getLsbD 2 = (secondAdd a' b (r b 0)).getLsbD 2 := he a a' b ha
  let f (a : BitVec 2) (j : S) := j.val (a.setWidth 3)
  have hf : Function.Injective f := by
    intro a a' e
    have ha : SameAnswers S (a.setWidth 3) (a'.setWidth 3) :=
      fun j hj => congrFun e ⟨j, hj⟩
    exact separate (r 2 0) (r 3 0) (Prod.ext (eq _ _ 2 ha) (eq _ _ 3 ha))
  have le := Fintype.card_le_of_injective f hf
  rw [card_word, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at le
  exact le.trans hS

example : IsPINIA2B fifteen ∧ ¬ HasRowBudget fifteen 1 :=
  ⟨fifteen_isPINIA2B, fun h => absurd (fifteen_budget_lower h) (by decide)⟩

private theorem low_bits : ∀ a a' b : W, a.getLsbD 0 = a'.getLsbD 0 →
    a.getLsbD 1 = a'.getLsbD 1 → secondAdd a b 0 = secondAdd a' b 0 := by
  decide +kernel

private theorem bitwiseGate {P : Prop} : false = true → P := by simp

private theorem sub_low : ∀ a a' b : BitVec 2, a.getLsbD 0 = a'.getLsbD 0 →
    (b ^^^ (a ^^^ 0)) - a = (b ^^^ (a' ^^^ 0)) - a' := by
  decide +kernel

example : IsSecureA2B (a2bTwoBit.circuit 2) ∧ HasRowBudget (a2bTwoBit.circuit 2) 1 := by
  refine ⟨isSecureA2B_a2bTwoBit, fun _ _ => 0,
    ⟨⟨⟨⟨trivial, bitwiseGate⟩, ?_⟩, bitwiseGate⟩, ?_⟩⟩
  · intro _ i
    refine ⟨{fun a => a.getLsbD i}, by simp, fun a a' b he => ?_⟩
    change (a + 0).getLsbD i = (a' + 0).getLsbD i
    simpa using he _ (Finset.mem_singleton_self _)
  · intro _ i
    refine ⟨{fun a => a.getLsbD 0}, by simp, fun a a' b he => ?_⟩
    exact congrArg (fun x : BitVec 2 => x.getLsbD i)
      (sub_low a a' b (he _ (Finset.mem_singleton_self _)))

/-- The all-zero tape attains the lower bound on the real program. -/
theorem fifteen_budget_iff (B : ℕ) : HasRowBudget fifteen B ↔ 2 ≤ B := by
  refine ⟨fifteen_budget_lower, fun h => ⟨fun _ _ => 0, ?_⟩⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨noArithmetic _ (by decide +kernel), ?_⟩, ?_⟩,
    bitwiseGate⟩, bitwiseGate⟩, bitwiseGate⟩, bitwiseGate⟩, bitwiseGate⟩, bitwiseGate⟩
  · intro _ i
    refine ⟨{fun a => a.getLsbD i}, by simp; omega, fun a a' _ he => ?_⟩
    change (a + (0 <<< 1)).getLsbD i = (a' + (0 <<< 1)).getLsbD i
    simpa using he _ (Finset.mem_singleton_self _)
  · intro _ i
    let f (a : W) := a.getLsbD 0
    let g (a : W) := a.getLsbD 1
    refine ⟨{f,g}, (Finset.card_le_two).trans h, fun a a' b he => ?_⟩
    exact congrArg (fun v : W => v.getLsbD i)
      (low_bits a a' b (he f (by simp)) (he g (by simp)))

private def counts (k : ℕ) :=
  [goubinA2B k, goubinA2BOneRand k, ksA2B k, logA2B k, evenA2B k, fast k, reuse k,
    cgvA2B 2 k, ksCgvA2B 2 k, recA2B 2 k, xorRecA2B 2 k,
    piniRecA2B 2 k, sparseRecA2B 2 k, strongSparseA2B 2 k].map (·.countOps arithmetic)

#guard [0,1,2,3,4,8,32].all fun k => counts k == [0,0,0,2,0,0,0,0,0,0,0,0,0,0]

end MaskingTest.Review.P1c
