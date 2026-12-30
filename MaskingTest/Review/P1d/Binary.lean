/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Seven
import Masking.Explore.PINIConv.TwoShare
import Masking.Tools.FastCheck.Decide

/-! A three-bit A2B witness for both restricted gate classes. -/

namespace MaskingTest.Review.P1d

open Masking Masking.PINILimits Masking.PINIConv

private abbrev B := BitVec 3

private def body : BuildM (wordSignature 3) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let p ← Word.xor 0 r
  let q ← Word.xor 1 r
  let u ← Word.sub (← Word.add 0 q) (← Word.xor 0 q)
  let v ← Word.sub p (← Word.sub 0 r)
  let t ← Word.xor u v
  let s ← Word.add r r
  let x ← Word.add (← Word.xor (← Word.add 0 t) t) s
  let y ← Word.add (← Word.xor (← Word.add 1 s) s) t
  pure [[x,y]]

/-- Compute both shifted products of the three-bit selector with binary gates. -/
def binaryA2B : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 body

#guard MaskedCircuit.buildOk 1 2 2 1 1 body
#guard fastIsPINI binaryA2B 1
#guard decide (Implements (binaryA2B.toGadget (wordInterp 3)) (addEncoding 2 B)
  (xorEncoding 2 3) id)

private def carry (a z : B) := (a + z) - (a ^^^ z)
private def masked (a b r : B) := carry a (b ^^^ r) ^^^ ((a ^^^ r) - (a - r))
private def half (a t : B) := (a + t) ^^^ t
private def first (a b r : B) := half a (masked a b r) + (r+r)
private def second (a b r : B) := half b (r+r) + masked a b r

private theorem masked_loc (g : B → B → B) :
    Loc {0} fun a b r => g a (masked a b r) := by
  have h : ∀ a b r, masked a b r = (((a &&& b) ^^^ r) <<< 1) := by decide +kernel
  simp only [h]
  exact loc_first (fun a z => g a (z <<< 1)) (fun a b r => (a &&& b) ^^^ r)
    (fun a b => xor_left_bijective _)

private theorem first_loc : Loc {0} first := by
  have h : ∀ a b r, first a b r = a ^^^ (((a &&& ((a &&& b) <<< 1)) ^^^ r) <<< 1) :=
    by decide +kernel
  rw [show first = _ from funext fun a => funext fun b => funext (h a b)]
  exact loc_first (fun a z => a ^^^ (z <<< 1)) (fun a b r => (a &&& ((a &&& b) <<< 1)) ^^^ r)
    (fun a b => xor_left_bijective _)

private theorem second_loc : Loc {1} second := by
  let w (a b : B) := (a &&& b) ^^^ (b &&& ((a &&& b) <<< 1))
  have h : ∀ a b r, second a b r = b ^^^ ((w a b ^^^ r) <<< 1) := by
    unfold w
    decide +kernel
  rw [show second = _ from funext fun a => funext fun b => funext (h a b)]
  exact loc_second (fun b z => b ^^^ (z <<< 1)) (fun a b r => w a b ^^^ r)
    (fun a b => xor_left_bijective _)

private abbrev LocalWire := {f : Ternary 3 // ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f}
private def left {f : Ternary 3} (h : Loc {0} f) : LocalWire := ⟨f,{0},by simp,h⟩
private def right {f : Ternary 3} (h : Loc {1} f) : LocalWire := ⟨f,{1},by simp,h⟩
private def mix (g : B → B → B) : LocalWire :=
  left (loc_first g (fun _ b r => b ^^^ r) (fun _ b => xor_left_bijective b))

private def wires : List LocalWire :=
  [left (loc_fst fun a _ => a), right (loc_snd fun b _ => b), left (loc_fst fun _ r => r),
   left (loc_fst (· ^^^ ·)), right (loc_snd (· ^^^ ·)), mix (· + ·), mix (· ^^^ ·),
   mix carry, left (loc_fst (· - ·)), left (loc_fst fun a r => (a ^^^ r) - (a-r)),
   left (masked_loc fun _ t => t), left (loc_fst fun _ r => r+r),
   left (masked_loc (· + ·)), left (masked_loc half), left first_loc,
   right (loc_snd fun b r => b + (r+r)), right (loc_snd fun b r => half b (r+r)),
   right second_loc]

private def wire (i : ℕ) : Ternary 3 := fun a b r => Word.valAt body.run'.2 (triple a b r) i
private theorem table : List.ofFn (fun i : Fin 18 => wire i) = wires.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem local_wires : WireLoc body.run'.2 := by
  intro i hi
  change i < 18 at hi
  have h : wire i ∈ wires.map Subtype.val := table ▸ List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S (wire i) from hf ▸ f.property)

private theorem masks : XorMasks binaryA2B := by
  refine ⟨⟨rfl,rfl⟩,⟨0,by change 0 < 15; decide⟩,⟨1,by change 1 < 15; decide⟩,
    fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h),?_,?_⟩
  all_goals
    intro a b r
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem h₀ : wire 14 = first := Option.some.inj (congrArg (fun xs => xs[14]?) table)
private theorem h₁ : wire 17 = second := Option.some.inj (congrArg (fun xs => xs[17]?) table)
private theorem ports : body.run'.1 = [[14,17]] := rfl

/-- Both XOR masks occur and the full trace satisfies the one-probe contract. -/
theorem binary_witness : XorMasks binaryA2B ∧ IsPINIA2B binaryA2B ∧ binaryA2B.size = 15 := by
  have hp := run_pair body ports
  refine ⟨masks,
    ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 body (by decide), ?_,
     isPINI_one_of_loc body hp local_wires ?_ ?_⟩,rfl⟩
  · have hc : ∀ a b r, first a b r ^^^ second a b r = a+b := by decide +kernel
    intro x r i
    change Fin 1 → B at r
    rw [Subsingleton.elim i 0]
    refine (congrArg xorSum (output_eq_valAt body hp x r)).trans ?_
    change xorSum _ = ∑ j, x 0 j
    rw [xorSum_two, Fin.sum_univ_two]
    change wire 14 (x 0 0) (x 0 1) (r 0) ^^^ wire 17 (x 0 0) (x 0 1) (r 0) = _
    rw [h₀,h₁,hc]
  · change Loc {0} (wire 14)
    rw [h₀]
    exact first_loc
  · change Loc {1} (wire 17)
    rw [h₁]
    exact second_loc

end MaskingTest.Review.P1d
