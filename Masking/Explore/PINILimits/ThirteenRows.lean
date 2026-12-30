/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Thirteen
public import Masking.Explore.PINILimits.Rows
meta import Lean.Elab.Tactic

/-!
# The exact row budget of the thirteen-gate circuit

At the last addition two choices of the second input distinguish
four rows for every choice of the random word. For the upper bound
take the random word to be the second input shifted right once.
-/

@[expose] public section

namespace Masking.PINILimits

namespace CarryRows

private abbrev W := BitVec 3

private def left (a b r : W) := ((a &&& (b ^^^ r)) ^^^ (r &&& ~~~a)) <<< 1
private def last (a b r : W) := ((b + (r <<< 1)) ^^^ (r <<< 1)) + left a b r
private def read (s t : W) (a : BitVec 2) :=
  ((last (a.setWidth 3) 2 s).getLsbD 2, (last (a.setWidth 3) 3 t).getLsbD 2)

private theorem distinguish : ∀ s t, Function.Injective (read s t) := by
  unfold Function.Injective
  decide +kernel

private theorem necessary {B : ℕ} (h : HasRowBudget thirteen B) : 2 ≤ B := by
  obtain ⟨r,hr⟩ := h
  change W → Fin 1 → W at r
  obtain ⟨S,hs,he⟩ := hr.2 rfl 2
  have eq (a a' b : W) (ha : SameAnswers S a a') :
      (last a b (r b 0)).getLsbD 2 = (last a' b (r b 0)).getLsbD 2 := by
    have e := he a a' b ha
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.withContext do
        goal.assign (← Lean.Elab.Term.elabTerm (Lean.mkIdent `e) none)
  let f (a : BitVec 2) (i : S) := i.val (a.setWidth 3)
  have hf : Function.Injective f := by
    intro a a' e
    have ha : SameAnswers S (a.setWidth 3) (a'.setWidth 3) :=
      fun j hj => congrFun e ⟨j,hj⟩
    exact distinguish (r 2 0) (r 3 0) (Prod.ext (eq _ _ 2 ha) (eq _ _ 3 ha))
  have hn := Fintype.card_le_of_injective f hf
  rw [card_word, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hn
  exact hn.trans hs

private def calcAt (j : Fin 3) (a b : W) :=
  let r := b >>> 1
  let t := left a b r
  if j = 0 then a + t else if j = 1 then ((a + t) ^^^ t) + (r <<< 1)
  else last a b r

private def f (j : Fin 3) (i : ℕ) (a : W) :=
  if j ≠ 2 ∧ i = 2 then a.getLsbD 2 else a.getLsbD 0
private def g (j : Fin 3) (i : ℕ) (a : W) :=
  if j ≠ 2 ∧ i = 2 then a.getLsbD 0 && a.getLsbD 1 else a.getLsbD 1

private theorem test : ∀ (j i : Fin 3) (a a' b : W),
    f j i a = f j i a' → g j i a = g j i a' →
    (calcAt j a b).getLsbD i = (calcAt j a' b).getLsbD i := by decide +kernel

private theorem enough {B : ℕ} (hb : 2 ≤ B) (j : Fin 3) (i : ℕ) :
    ∃ S : Finset (W → Bool), S.card ≤ B ∧ ∀ a a' b, SameAnswers S a a' →
      (calcAt j a b).getLsbD i = (calcAt j a' b).getLsbD i := by
  refine ⟨{f j i,g j i},Finset.card_le_two.trans hb,fun a a' b ha => ?_⟩
  by_cases hi : i < 3
  · exact test j ⟨i,hi⟩ a a' b (ha _ (by simp)) (ha _ (by simp))
  · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]

private theorem skip {P : Prop} : false = true → P := by simp

private theorem upper {B : ℕ} (hb : 2 ≤ B) : HasRowBudget thirteen B := by
  refine ⟨fun b _ => b >>> 1, ?_⟩
  refine ⟨⟨⟨⟨⟨⟨?_,fun _ => ?_⟩,skip⟩,fun _ => ?_⟩,?_⟩,skip⟩,fun _ => ?_⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨trivial,skip⟩,skip⟩,skip⟩,skip⟩,skip⟩,skip⟩,skip⟩
  · run_tac
      let p ← Lean.Elab.Term.elabTerm (← `(enough $(Lean.mkIdent `hb) 0)) none
      (← Lean.Elab.Tactic.getMainGoal).assign p
  · run_tac
      let p ← Lean.Elab.Term.elabTerm (← `(enough $(Lean.mkIdent `hb) 1)) none
      (← Lean.Elab.Tactic.getMainGoal).assign p
  · refine fun _ _ => ⟨∅,by simp,fun a a' b _ => ?_⟩
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)
  · run_tac
      let p ← Lean.Elab.Term.elabTerm (← `(enough $(Lean.mkIdent `hb) 2)) none
      (← Lean.Elab.Tactic.getMainGoal).assign p

end CarryRows

/-- Two questions per arithmetic bit suffice and one does not. -/
theorem thirteen_budget_iff (B : ℕ) : HasRowBudget thirteen B ↔ 2 ≤ B :=
  ⟨CarryRows.necessary, CarryRows.upper⟩

end Masking.PINILimits
