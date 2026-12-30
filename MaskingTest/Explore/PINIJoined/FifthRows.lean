/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.StageRows
import Masking.Explore.A2BCost.Small
import Lean.Elab.Tactic

namespace Masking.PINIJoined
open PINIConv PINILimits Cslib.Circuits A2BCostAlt

private theorem collision {k : ℕ} (S : Finset (BitVec k → Bool)) (h : S.card ≤ 1)
    (a b c : BitVec k) : SameAnswers S a b ∨ SameAnswers S a c ∨ SameAnswers S b c := by
  by_cases he : S = ∅
  · exact .inl (by simp [SameAnswers,he])
  have e := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)
  obtain ⟨f,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  simp only [SameAnswers,Finset.mem_singleton,forall_eq]
  cases f a <;> cases f b <;> cases f c <;> simp

private def One {k : ℕ} (f : BitVec k → BitVec k → Bool) :=
  ∃ S : Finset (BitVec k → Bool), S.card ≤ 1 ∧
    ∀ a a' b, SameAnswers S a a' → f a b = f a' b

private def separates {N : ℕ} (x : BitVec 2 → BitVec 2 → Fin N → BitVec 2) :
    {g : ℕ} → Program (wordSignature 2) N g → Bool
  | _, .empty => false
  | _, .gate p l =>
    let f a b := ((p.gate l).trace (wordInterp 2) (x a b) (.gate (Fin.last _))).getLsbD 1
    arithmetic l.op && f 0 1 != f 1 1 && f 0 0 != f 2 0 && f 1 0 != f 2 0

private theorem separated {N g : ℕ} {x : BitVec 2 → BitVec 2 → Fin N → BitVec 2}
    (p : Program (wordSignature 2) N g) (h : RowBudget 1 x p) : separates x p = false := by
  cases p with
  | empty => rfl
  | gate p l =>
    cases he : arithmetic l.op with
    | false => simp [separates,he]
    | true =>
      obtain ⟨S,hs,e⟩ := h.2 he 1
      dsimp only [separates]
      rcases collision S hs 0 1 2 with d | d | d
      · rw [e 0 1 1 d]; simp
      · rw [e 0 2 0 d]; simp
      · rw [e 1 2 0 d]; simp

private theorem deterministic (c : A2BCircuit 2) (hw : c.randCount = 0)
    (he : separates (fun a b => c.inputVec (fun _ => ![a,b]) (fun _ => 0)) c.program = true) :
    ¬ HasRowBudget c 1 := by
  rintro ⟨r,h⟩
  have e : r = fun _ _ => 0 := by
    funext a i
    have := i.isLt
    exfalso
    omega
  subst r
  exact Bool.false_ne_true ((separated _ h).symm.trans he)

example : ¬ BinaryWord (a2bTwoBitNoRand.circuit 2) ∧
    ¬ SeparateArithmetic (a2bTwoBitNoRand.circuit 2) ∧
    ¬ HasRowBudget (a2bTwoBitNoRand.circuit 2) 1 := by
  have hn := deterministic (a2bTwoBitNoRand.circuit 2) rfl (by decide +kernel)
  exact ⟨fun h => Nat.zero_ne_one h.1,fun h => hn h.rows,hn⟩

private abbrev W := BitVec 3

private def high (v : W) := v.getLsbD 2

private def carryBit (d : Bool) (a b r : W) :=
  let t := ((a &&& (b ^^^ r)) ^^^ (r &&& ~~~a)) <<< 1
  high ((if d then (b + (r <<< 1)) ^^^ (r <<< 1) else b) + t)

private theorem fixed (s : W → W) (h : One fun a b => high (a+s b)) (b : W) :
    (s b).setWidth 2 = (s 0).setWidth 2 := by
  obtain ⟨S,hs,e⟩ := h
  let u := s 0
  have p : ∀ x y : W, high (-x+y) = high (3-x+y) → y.setWidth 2 = x.setWidth 2 := by
    decide +kernel
  have q : ∀ x : W, high (-x+x) ≠ high (4-x+x) ∧ high (3-x+x) ≠ high (4-x+x) := by
    decide +kernel
  rcases collision S hs (-u) (3-u) (4-u) with d | d | d
  · exact p u (s b) (e _ _ b d)
  · exact ((q u).1 (e _ _ 0 d)).elim
  · exact ((q u).2 (e _ _ 0 d)).elim

private theorem vary (d : Bool) (s r : W → W) (h : One fun a b => high (a+s b)) :
    ¬ One (fun a b => carryBit d (a+s b) (b-s b) (r b)) := by
  have p : ∀ (j : Bool) (x y z : W), y.setWidth 2 = x.setWidth 2 →
      carryBit j (-x+y) (x+3-y) z ≠ carryBit j (1-x+y) (x+3-y) z := by decide +kernel
  have q : ∀ (j : Bool) (x y z : W), y.setWidth 2 = x.setWidth 2 →
      carryBit j (-x+y) (x+2-y) z ≠ carryBit j (2-x+y) (x+2-y) z ∧
      carryBit j (1-x+y) (x+2-y) z ≠ carryBit j (2-x+y) (x+2-y) z := by decide +kernel
  rintro ⟨S,hs,e⟩
  let u := s 0
  have z := q d u (s (u+2)) (r (u+2)) (fixed s h _)
  rcases collision S hs (-u) (1-u) (2-u) with b | b | b
  · exact p d u _ (r (u+3)) (fixed s h _) (e _ _ (u+3) b)
  · exact z.1 (e _ _ (u+2) b)
  · exact z.2 (e _ _ (u+2) b)

private def fresh (c : A2BCircuit 3) := seqCircuit c (addRefreshTwo 3) (addRefreshTwo_wellFormed 3)

private theorem thirteen_fresh : ¬ HasRowBudget (fresh thirteen) 1 := by
  rintro ⟨r,h⟩
  change W → Fin 2 → W at r
  apply vary true (fun b => r b 0) (fun b => r b 1)
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 rfl 2
  · have e := h.2 rfl 2
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.withContext do
        goal.assign (← Lean.Elab.Term.elabTerm (Lean.mkIdent `e) none)

private theorem fifteen_fresh : ¬ HasRowBudget (fresh fifteen) 1 := by
  rintro ⟨r,h⟩
  change W → Fin 2 → W at r
  apply vary false (fun b => r b 0) (fun b => r b 1)
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 rfl 2
  · have e := h.1.1.1.1.1.1.2 rfl 2
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.withContext do
        goal.assign (← Lean.Elab.Term.elabTerm (Lean.mkIdent `e) none)

example : ∀ c : A2BCircuit 3, c = thirteen ∨ c = fifteen →
    ¬ BinaryWord (fresh c) ∧ ¬ SeparateArithmetic (fresh c) ∧ ¬ HasRowBudget (fresh c) 1 := by
  rintro _ (rfl | rfl)
  · exact ⟨fun h => (by decide : 2 ≠ 1) h.1,fun h => thirteen_fresh h.rows,thirteen_fresh⟩
  · exact ⟨fun h => (by decide : 2 ≠ 1) h.1,fun h => fifteen_fresh h.rows,fifteen_fresh⟩

end Masking.PINIJoined
