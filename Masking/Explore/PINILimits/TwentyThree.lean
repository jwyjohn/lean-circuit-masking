/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.LogA2B
public import Masking.Security.MixedPINI.OneRand
meta import Lean.Elab.Tactic

/-!
# A shorter first carry at width four

The first carry of the one-word circuit uses the same AND twice in an
XOR expression. Cancel the two terms and retain the remaining wires.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv Cslib.Circuits

/-- A first carry with three gates followed by two ordinary carry steps. -/
def twentyThreeBody : BuildM (wordSignature 4) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let t ← Word.shl r 1
  let x ← Word.xor r 1
  let u ← Word.and r x
  let p ← Word.xor t 0
  let g ← Word.xor r p
  let v ← Word.and g 1
  let b ← Word.xor u v
  let w ← Word.and t 0
  let ω ← Word.xor b w
  let h ← Word.and t 1
  let z ← Word.xor h b
  let t ← Word.shl z 1
  let t ← goubinA2BLoopM 0 1 ω 2 t
  let out ← Word.xor g t
  pure [[out,x]]

/-- The four-bit A2B circuit with one random word. -/
def twentyThree : A2BCircuit 4 := MaskedCircuit.build 1 2 2 1 1 twentyThreeBody

namespace FirstCarry

private abbrev B := BitVec 4
private abbrev X := Fin 1 → Fin 2 → B
private abbrev R := Fin 1 → B
private abbrev small := twentyThree.toGadget (wordInterp 4)
private abbrev large := (goubinA2BOneRand 4).toGadget (wordInterp 4)

private def keep (i : Fin 23) : Fin 25 :=
  ⟨if i.val < 10 then i.val else i.val + 2, by split <;> omega⟩

private def values (step : B → B → B → B) (a b r : B) : List B :=
  let t := r <<< 1
  let x := r ^^^ b
  let u := r &&& x
  let p := t ^^^ a
  let g := r ^^^ p
  let v := g &&& b
  let q := u ^^^ v
  let w := t &&& a
  let ω := q ^^^ w
  let h := t &&& b
  let z := step h q w
  let s := z <<< 1
  let i := s &&& b
  let j := i ^^^ ω
  let m := s &&& a
  let l := j ^^^ m
  let d := l <<< 1
  let e := d &&& b
  let f := e ^^^ ω
  let y := d &&& a
  let o := f ^^^ y
  let c := o <<< 1
  [t,x,u,p,g,v,q,w,ω,h,z,s,i,j,m,l,d,e,f,y,o,c,g ^^^ c]

private theorem short_table (x : X) (r : R) :
    List.ofFn (fun i : Fin 23 => small.wire (some (.gate i)) x r) =
      values (fun h q _ => h ^^^ q) (x 0 0) (x 0 1) (r 0) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem full_table (x : X) (r : R) :
    List.ofFn (fun i : Fin 23 => large.wire (some (.gate (keep i))) x r) =
      values (fun h q w => (h ^^^ (q ^^^ w)) ^^^ w) (x 0 0) (x 0 1) (r 0) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem gates (i : Fin 23) :
    small.wire (some (.gate i)) = large.wire (some (.gate (keep i))) := by
  funext x r
  have h := full_table x r
  have he : (fun h q w : B => (h ^^^ (q ^^^ w)) ^^^ w) = fun h q _ => h ^^^ q := by
    funext h q w
    simp [BitVec.xor_assoc]
  rw [he, ← short_table] at h
  exact congrFun (List.ofFn_injective h.symm) i

private theorem out (l : Fin 1) (j : Fin 2) :
    small.wire (small.out l j) = large.wire (large.out l j) := by
  fin_cases l
  fin_cases j
  · exact gates 22
  · exact gates 1

end FirstCarry

open FirstCarry

/-- Every retained wire has the same function as in the one-word conversion. -/
theorem twentyThree_isSNI : IsSNI (twentyThree.toGadget (wordInterp 4)) 1 := by
  obtain ⟨hw,ho⟩ := (isSNI_one_iff_wire _).mp (goubinA2BOneRand_isSNI 4)
  apply (isSNI_one_iff_wire _).mpr
  constructor
  · rintro (_ | i | i)
    · exact hw none
    · exact hw (some (.input i))
    · change Fin 23 at i
      rw [gates i]
      exact hw _
  · intro l j
    rw [out l j]
    exact ho l j

/-- The four-bit circuit implements A2B and satisfies 1-PINI. -/
theorem twentyThree_isPINIA2B : IsPINIA2B twentyThree := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 twentyThreeBody (by decide), ?_,
    IsSNI.isPINI_each_order twentyThree_isSNI 1⟩
  intro x r i
  have he : small.output x r i = large.output x r i := by
    funext j
    exact congrFun (congrFun (out i j) x) r
  rw [he]
  exact goubinA2BOneRand_implements 4 x r i

/-- The exact costs at width four. -/
theorem twentyThree_cost : twentyThree.size = 23 ∧ twentyThree.randCount = 1 := ⟨rfl,rfl⟩

/-- The two-share PINI minimum at width four is at most twenty-three. -/
theorem piniA2BGateComplexity_four_le : piniA2BGateComplexity 4 ≤ 23 := by
  have h := minCost_le (cost := fun c : A2BCircuit 4 => c.size) twentyThree_isPINIA2B
  rw [twentyThree_cost.1] at h
  exact h

end Masking.PINILimits
