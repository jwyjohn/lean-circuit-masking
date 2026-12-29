/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OverflowModel
import Mathlib.Tactic.FinCases
meta import Lean.Elab.Tactic

/-!
# The four-bit wire table

The equality of the wire tables uses the actual shifts of the two
physical words. The packing identities then give the independent
two-bit masks of the layer proof.
-/

@[expose] public section

namespace Masking.PINILimits.Overflow

open Layers Packing Cslib.Circuits

private abbrev B := BitVec 4
private abbrev R := BitVec 2
private abbrev A := Tape R
private abbrev Trace := (Fin 3 → B) → A → B

/-- Combine two logical tapes. -/
def pack (l h : BitVec 2) : BitVec 4 := l.zeroExtend 4 ||| (h.zeroExtend 4 <<< 2)

/-- Read the two bit pairs of one word. -/
def split (x : BitVec 4) : BitVec 2 × BitVec 2 := (x.setWidth 2,(x >>> 2).setWidth 2)

/-- Interleave the four tapes into two words. -/
def words : Tape (BitVec 2) ≃ BitVec 4 × BitVec 4 where
  toFun r := (pack r.1 r.2.2.2,pack r.2.1 r.2.2.1)
  invFun z := ((split z.1).1,(split z.2).1,(split z.2).2,(split z.1).2)
  left_inv := by
    have h : ∀ a b, split (pack a b) = (a,b) := by decide
    intro r
    simp only [h]
  right_inv := by
    have h : ∀ x : B, pack (split x).1 (split x).2 = x := by decide
    intro z
    simp only [h]

/-- Put the outer pair and the inner pair into the two physical words. -/
def physical : Tape (BitVec 2) ≃ (Fin 2 → BitVec 4) :=
  words.trans (finTwoArrowEquiv (BitVec 4)).symm

private def pad (w : B) (i : Fin 3) : H :=
  let x := lowBit w
  let y : H := ⟨(w <<< 2) &&& 8, (by decide : ∀ a : B, a &&& 8 = 0 ∨ a &&& 8 = 8) _⟩
  ![x,y,plus x y] i

private abbrev Pads := A → Tape (Fin 3 → H)

private def realPads : Pads := fun r =>
  (pad (words r).1,pad (words r).2,pad ((words r).2 >>> 2),pad ((words r).1 >>> 2))

private def ideal : Pads := fun r =>
  (fun i => bit (mask i r.1),fun i => bit (mask i r.2.1),
    fun i => bit (mask i r.2.2.1),fun i => bit (mask i r.2.2.2))

private theorem pads_eq : realPads = ideal := by
  have h : ∀ a b i, pad (pack a b) i = bit (mask i a) ∧
      pad (pack a b >>> 2) i = bit (mask i b) := by decide +kernel
  funext r
  exact Prod.ext (funext fun i => (h r.1 r.2.2.2 i).1)
    (Prod.ext (funext fun i => (h r.2.1 r.2.2.1 i).1)
      (Prod.ext (funext fun i => (h r.2.1 r.2.2.1 i).2) (funext fun i => (h r.1 r.2.2.2 i).2)))

private def layerOne (p : Pads) (x : Fin 3 → B) (r : A) (i : Fin 3) : Mid :=
  (x i,low.val (x i) (x (i+1)) ((p r).1 i))

private def layerThree (d : Bool) (p : Pads) (x : Fin 3 → B) (r : A) (i : Fin 3) : Full :=
  let y := layerOne p x r
  (y i,(majority d).val (y i) (y (i+1)) ((p r).2.1 i),
    (middle d).val (y i) (y (i+1)) ((p r).2.2.1 i))

private abbrev Entry (d : Bool) := {f : Pads → Trace // (layers d).Allowed (f ideal)}

private def rawPad (d : Bool) (outer : Bool) (g : B → B) : Entry d :=
  if outer then ⟨fun _ _ r => g (words r).1,(layers d).outer (fun z => g (pack z.1 z.2))⟩
  else ⟨fun _ _ r => g (words r).2,(layers d).inner (fun z => g (pack z.1 z.2))⟩

private def inputs (d : Bool) (i : Fin 3) (a : Obs B B) : Entry d :=
  ⟨fun p x r => a.val (x i) (x (i+1)) ((p r).1 i),(layers d).first (a.cell id i)⟩

private def mids (d c : Bool) (i : Fin 3) (a : Obs Mid Mid) : Entry d :=
  ⟨fun p x r => a.val (layerOne p x r i) (layerOne p x r (i+1))
    (if c then (p r).2.2.1 i else (p r).2.1 i),by
      cases c
      · exact (layers d).middle (a.cell id i) false
      · exact (layers d).middle (a.cell id i) true⟩

private def finals (d : Bool) (i : Fin 3) (a : Obs Full Near) : Entry d :=
  ⟨fun p x r => a.val (layerThree d p x r i) (project (layerThree d p x r (i+1)))
    ((p r).2.2.2 i),last_allowed d a i⟩

private def padList (d outer hi : Bool) : List (Entry d) :=
  let f := fun g : B → B => rawPad d outer fun w => g (if hi then w >>> 2 else w)
  [f (· <<< 3),f (· <<< 2),f (fun _ => 8),f (fun w => (w <<< 2) &&& 8),
   f (fun w => (w <<< 3) ^^^ ((w <<< 2) &&& 8))]

private def cols {X Y : Type} (j : Nat) (g : X → Mid) : List (Obs X Y) :=
  [own (fun x => (g x).1 <<< j),own (fun _ => 8),
   own (fun x => (col j true (g x)).val),own (fun x => (col j false (g x)).val)]

private def putList (d : Bool) : List (Obs Full Near) :=
  [own (fun x => x.1.2.val >>> 2),own (fun x => x.1.1 ^^^ (x.1.2.val >>> 2)),
   own (fun x => x.2.2.val >>> 1),own lowerWord,answer d]

private def three {α : Type} (g : Fin 3 → List α) := g 0 ++ g 1 ++ g 2

private def table (d : Bool) : List (Entry d) :=
  [rawPad d false (· >>> 2),rawPad d true (· >>> 2)] ++ padList d true false ++
  three (fun i => [inputs d i (own (· <<< 3))]) ++
  three (fun i => (start.steps lowBit lowBit).map (inputs d i)) ++
  three (fun i => (cols 2 id).map (mids d false i)) ++
  padList d false false ++
  three (fun i => (start.steps (col 2 d) (col 2 d)).map (mids d false i)) ++
  padList d false true ++
  three (fun i => (nextList (col 2 d) (col 2 (!d)) Prod.snd (col 2 d) Prod.snd).map
    (mids d true i)) ++
  three (fun i => (cols 1 (fun x => (x.1.1,x.2.2))).map (finals d i)) ++
  padList d true true ++ three (fun i => (lastList d).map (finals d i)) ++
  three (fun i => (putList d).map (finals d i))

private abbrev G (d : Bool) := (cycleFour d).toGadget (wordInterp 4)

-- Check each equation using the proposed table for the earlier wires.
private def equations {n : Nat} (inputs : (Fin 3 → B) → A → Fin n → B) :
    {k : Nat} → Program (wordSignature 4) n k → (Fin k → Trace) → List Trace
  | _, .empty, _ => []
  | _, .gate p l, f =>
      (fun x r => l.eval (wordInterp 4) (inputs x r) (fun j => f j.castSucc x r)) ::
        equations inputs p (fun j => f j.castSucc)

private theorem checked {n k : Nat} (inputs : (Fin 3 → B) → A → Fin n → B)
    (p : Program (wordSignature 4) n k) (f : Fin k → Trace)
    (ok : equations inputs p f = (List.ofFn f).reverse) (j : Fin k) (x : Fin 3 → B) (r : A) :
    p.eval (wordInterp 4) (inputs x r) j = f j x r := by
  induction p with
  | empty => exact Fin.elim0 j
  | gate p l ih =>
    rw [equations,List.ofFn_succ',List.concat_eq_append,List.reverse_append,
      List.reverse_singleton,List.singleton_append] at ok
    obtain ⟨hl,he⟩ := List.cons.inj ok
    have h := ih _ he
    cases j using Fin.lastCases with
    | cast j => exact (Program.eval_gate_castSucc _ _ _ _ _).trans (h j)
    | last =>
      rw [Program.eval_gate_last,funext h]
      exact congrFun (congrFun hl x) r

private theorem length_eq (d : Bool) : (cycleFour d).size = (table d).length := by
  cases d <;> decide +kernel

private def entry (d : Bool) (j : Fin (cycleFour d).size) : Entry d :=
  (table d).get (j.cast (length_eq d))

private def source (d : Bool) (x : Fin 3 → B) (r : A) :=
  (cycleFour d).inputVec (fun _ => x) (physical r)

private theorem table_eq (d : Bool) :
    equations (source d) (cycleFour d).program (fun j => (entry d j).val realPads) =
      (List.ofFn (fun j => (entry d j).val realPads)).reverse := by
  cases d
  all_goals
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem gate_eq (d : Bool) (j : Fin (cycleFour d).size) :
    value (G d) physical (some (.gate j)) = (entry d j).val ideal := by
  refine Eq.trans ?_ (congrArg (entry d j).val pads_eq)
  exact funext fun x => funext fun r => checked _ _ _ (table_eq d) j x r

private theorem wires (d : Bool) : ∀ w, (layers d).Allowed (value (G d) physical w) := by
  rintro (_ | (i | j))
  · exact (rawPad d true (fun _ => 0)).property
  · change Fin 5 at i
    fin_cases i
    · exact (inputs d 0 (own id)).property
    · exact (inputs d 1 (own id)).property
    · exact (inputs d 2 (own id)).property
    · exact (rawPad d true id).property
    · exact (rawPad d false id).property
  · exact (gate_eq d j).symm ▸ (entry d j).property

private def port (d : Bool) (i : Fin 3) : Fin (cycleFour d).size :=
  ⟨194 + 5 * i.val,by
    have : (cycleFour d).size = 205 := by cases d <;> decide +kernel
    omega⟩

private theorem out_idx (d : Bool) (i : Fin 3) : (G d).out 0 i = some (.gate (port d i)) := by
  cases d <;> fin_cases i <;> decide +kernel

/-- The outputs of the physical circuit are the three corrected words. -/
theorem output (d : Bool) (i : Fin 3) :
    value ((cycleFour d).toGadget (wordInterp 4)) physical
      (((cycleFour d).toGadget (wordInterp 4)).out 0 i) = result d i := by
  refine (congrArg (value (G d) physical) (out_idx d i)).trans ((gate_eq d (port d i)).trans ?_)
  cases d <;> fin_cases i
  all_goals
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

end Overflow

/-- The four-bit circuit satisfies order-two PINI with both physical words observable. -/
theorem cycleFour_isPINI (d : Bool) : IsPINI ((cycleFour d).toGadget (wordInterp 4)) 2 :=
  (Overflow.valid d).isPINI _ Overflow.physical (Overflow.wires d) (Overflow.output d)

end Masking.PINILimits
