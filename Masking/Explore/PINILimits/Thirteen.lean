/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.TwoShare
public import Masking.Explore.PINIConv.LogA2B
meta import Lean.Elab.Tactic

/-!
# Three-bit conversion with thirteen gates

Mask the word of generate bits by a selector. Shift the two resulting
shares to obtain even words s and t. The word (a + t) XOR t equals
a XOR the carry-in word of a + t. Add s to this result.
Exchange s and t for the second output.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv Cslib.Circuits

/-- One masked selector, two shifts and three gates per output. -/
def thirteenBody : BuildM (wordSignature 3) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let u ← Word.and 0 (← Word.xor 1 r)
  let v ← Word.and r (← Word.not 0)
  let m ← Word.xor u v
  let s ← Word.shl r 1
  let t ← Word.shl m 1
  let x ← Word.add (← Word.xor (← Word.add 0 t) t) s
  let y ← Word.add (← Word.xor (← Word.add 1 s) s) t
  pure [[x,y]]

/-- Two shares, width three and one random word. -/
def thirteen : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 thirteenBody

namespace Thirteen

private abbrev B := BitVec 3
private abbrev T := Ternary 3

private def m (a b r : B) := (a &&& (b ^^^ r)) ^^^ (r &&& ~~~a)
private def half (a r : B) := (a + (r <<< 1)) ^^^ (r <<< 1)
private def first (a b r : B) := half a (m a b r) + (r <<< 1)
private def second (a b r : B) := half b r + (m a b r <<< 1)

private theorem generate : ∀ a b r, m a b r = (a &&& b) ^^^ r := by decide +kernel

private theorem m_perm (a b : B) : Function.Bijective (m a b) := by
  rw [show m a b = ((a &&& b) ^^^ ·) from funext (generate a b)]
  exact xor_left_bijective _

private theorem correct : ∀ a b r, first a b r ^^^ second a b r = a + b := by decide +kernel

private theorem first_loc : Loc {0} first := by
  let w (a b : B) := a &&& ((a &&& b) <<< 1)
  have e : ∀ a b r, first a b r = a ^^^ ((w a b ^^^ r) <<< 1) := by
    unfold w
    decide +kernel
  rw [show first = _ from funext fun a => funext fun b => funext (e a b)]
  exact loc_first (fun a z => a ^^^ (z <<< 1)) (fun a b r => w a b ^^^ r)
    (fun a b => xor_left_bijective _)

private theorem second_loc : Loc {1} second := by
  let w (a b : B) := (a &&& b) ^^^ (b &&& ((a &&& b) <<< 1))
  have e : ∀ a b r, second a b r = b ^^^ ((w a b ^^^ r) <<< 1) := by
    unfold w
    decide +kernel
  rw [show second = _ from funext fun a => funext fun b => funext (e a b)]
  exact loc_second (fun b z => b ^^^ (z <<< 1)) (fun a b r => w a b ^^^ r)
    (fun a b => xor_left_bijective _)

private abbrev Local (f : T) := ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f
private def left {f : T} (h : Loc {0} f) : {f : T // Local f} := ⟨f,{0},by simp,h⟩
private def right {f : T} (h : Loc {1} f) : {f : T // Local f} := ⟨f,{1},by simp,h⟩

private def wires : List {f : T // Local f} :=
  [left (loc_fst (fun a _ => a)), right (loc_snd (fun b _ => b)),
   left (loc_fst (fun _ r => r)), right (loc_snd (fun b r => b ^^^ r)),
   left (loc_first (· &&& ·) (fun _ b r => b ^^^ r) (fun _ b => xor_left_bijective b)),
   left (loc_fst (fun a _ => ~~~a)), left (loc_fst (fun a r => r &&& ~~~a)),
   left (loc_first (fun _ z => z) m m_perm),
   left (loc_fst (fun _ r => r <<< 1)), left (loc_first (fun _ z => z <<< 1) m m_perm),
   left (loc_first (fun a z => a + (z <<< 1)) m m_perm),
   left (loc_first half m m_perm), left first_loc,
   right (loc_snd (fun b r => b + (r <<< 1))), right (loc_snd half), right second_loc]

private def wire (i : ℕ) : T := fun a b r => Word.valAt thirteenBody.run'.2 (triple a b r) i

private theorem table : List.ofFn (fun i : Fin 16 => wire i) = wires.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem wireLoc : WireLoc thirteenBody.run'.2 := by
  intro i hi
  change i < 16 at hi
  have h : wire i ∈ wires.map Subtype.val := by
    rw [← table, List.mem_ofFn]
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show Local (wire i) from hf ▸ f.property)

private theorem at_first : wire 12 = first :=
  Option.some.inj (congrArg (fun xs => xs[12]?) table)

private theorem at_second : wire 15 = second :=
  Option.some.inj (congrArg (fun xs => xs[15]?) table)

private theorem ports : thirteenBody.run'.1 = [[12,15]] := rfl

end Thirteen

open Thirteen

/-- The addition and XOR circuit implements A2B and satisfies 1-PINI. -/
theorem thirteen_isPINIA2B : IsPINIA2B thirteen := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 thirteenBody (by decide), ?_,
    isPINI_one_of_loc thirteenBody (run_pair thirteenBody ports) wireLoc ?_ ?_⟩
  · intro x r i
    change Fin 1 → BitVec 3 at r
    rw [Subsingleton.elim i 0]
    refine (congrArg xorSum (output_eq_valAt thirteenBody (run_pair thirteenBody ports) x r)).trans ?_
    change xorSum _ = ∑ j, x 0 j
    rw [xorSum_two, Fin.sum_univ_two]
    change wire 12 (x 0 0) (x 0 1) (r 0) ^^^ wire 15 (x 0 0) (x 0 1) (r 0) = _
    rw [at_first, at_second, correct]
  · change Loc {0} (wire 12)
    rw [at_first]
    exact first_loc
  · change Loc {1} (wire 15)
    rw [at_second]
    exact second_loc

/-- The exact gate and random word costs of the three-bit circuit. -/
theorem thirteen_cost : thirteen.size = 13 ∧ thirteen.randCount = 1 := ⟨rfl,rfl⟩

/-- The low bit of the second output reveals the low bit of the second share. -/
theorem thirteen_not_isSNI : ¬ IsSNI (thirteen.toGadget (wordInterp 3)) 1 := by
  apply not_isSNI_one_of_out thirteenBody (run_pair thirteenBody ports) 0 0 0 1
  change ∀ r s, wire 15 0 0 r ≠ wire 15 0 1 s
  rw [at_second]
  decide +kernel

/-- Use the existing tape to mask both outputs of the three-bit conversion. -/
def strongThreeBody : BuildM (wordSignature 3) 3 (List (List WireId)) := do
  let _ ← thirteenBody
  let x ← Word.xor 12 2
  let y ← Word.xor 15 2
  pure [[x,y]]

/-- The two-share SNI conversion with fifteen gates and one random word. -/
def strongThree : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 strongThreeBody

/-- The two-share PINI minimum at width three is at most thirteen. -/
theorem piniA2BGateComplexity_three_le_thirteen : piniA2BGateComplexity 3 ≤ 13 := by
  have h := minCost_le (cost := fun c : A2BCircuit 3 => c.size) thirteen_isPINIA2B
  rw [thirteen_cost.1] at h
  exact h

namespace Thirteen

private def high (a b r : B) : B := first a b r ^^^ r
private def lowOut (a b r : B) : B := second a b r ^^^ r

private theorem high_perm (a b : B) : Function.Bijective (high a b) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(by decide +kernel : ∀ a b, Function.Injective (high a b)) a b,rfl⟩

private theorem high_free : Loc ∅ high := loc_none id high high_perm

private theorem low_free : Loc ∅ lowOut := by
  have e : lowOut = fun a b r => (a+b) ^^^ high a b r := by
    funext a b r
    rw [lowOut,high,← correct a b r,BitVec.xor_assoc]
    rw [xor_left_comm (second a b r),xor_cancel_left]
  rw [e]
  exact loc_none id _ fun a b => (xor_left_bijective _).comp (high_perm a b)

private def extraWires : List {f : T // Local f} :=
  wires ++ [⟨high,∅,by simp,high_free⟩,⟨lowOut,∅,by simp,low_free⟩]

private def extra (i : ℕ) : T := fun a b r => Word.valAt strongThreeBody.run'.2 (triple a b r) i

private theorem extra_table : List.ofFn (fun i : Fin 18 => extra i) =
    extraWires.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem extra_loc : WireLoc strongThreeBody.run'.2 := by
  intro i hi
  change i < 18 at hi
  have h : extra i ∈ extraWires.map Subtype.val := by
    rw [← extra_table,List.mem_ofFn]
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show Local (extra i) from hf ▸ f.property)

private theorem high_eq : extra 16 = high :=
  Option.some.inj (congrArg (fun xs => xs[16]?) extra_table)

private theorem low_eq : extra 17 = lowOut :=
  Option.some.inj (congrArg (fun xs => xs[17]?) extra_table)

private theorem strong_ports : strongThreeBody.run'.1 = [[16,17]] := rfl

end Thirteen

/-- One word suffices to simulate both output probes without input shares, one at a time. -/
theorem strongThree_isSNI : IsSNI (strongThree.toGadget (wordInterp 3)) 1 := by
  apply isSNI_one_of_wire
  · intro w
    obtain ⟨S,hS,h⟩ := wires_simulatable strongThreeBody extra_loc w
    exact ⟨fun _ => S,fun _ => hS,h⟩
  · intro l j
    rw [Subsingleton.elim l 0]
    have hi : Loc ∅ (extra 16) := high_eq.symm ▸ high_free
    have hj : Loc ∅ (extra 17) := low_eq.symm ▸ low_free
    have ho := out_simulatable strongThreeBody (run_pair strongThreeBody strong_ports) hi hj j
    simp only [ite_self] at ho
    exact ho

/-- The additional output masks cancel in the decoded word. -/
theorem strongThree_isPINIA2B : IsPINIA2B strongThree := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 strongThreeBody (by decide),
    ?_,strongThree_isSNI.isPINI_each_order 1⟩
  intro x r i
  change Fin 1 → BitVec 3 at r
  rw [Subsingleton.elim i 0]
  refine (congrArg xorSum (output_eq_valAt strongThreeBody
    (run_pair strongThreeBody strong_ports) x r)).trans ?_
  change xorSum _ = ∑ j, x 0 j
  rw [xorSum_two,Fin.sum_univ_two]
  change extra 16 (x 0 0) (x 0 1) (r 0) ^^^ extra 17 (x 0 0) (x 0 1) (r 0) = _
  rw [high_eq,low_eq,high,lowOut,BitVec.xor_assoc,xor_left_comm (r 0)]
  simp [correct]

/-- The SNI conversion at width three uses fifteen gates and one random word. -/
theorem strongThree_cost : strongThree.size = 15 ∧ strongThree.randCount = 1 := ⟨rfl,rfl⟩

end Masking.PINILimits
