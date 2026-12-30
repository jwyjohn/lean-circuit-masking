/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.A2BCost.Small
import Masking.Explore.PINILimits.SeparateArithmetic
import Masking.Tools.FastCheck.Decide

/-! Small A2B witnesses for the arithmetic restriction. -/

namespace MaskingTest.Review.P1d

open Masking Masking.PINILimits Masking.PINIConv

example : ¬ SeparateArithmetic (a2bTwoBit.circuit 2) := by
  intro h
  rcases (h (fun _ => 0)).2 rfl with ha | hb
  · exact (by decide : (1 : BitVec 2) ≠ 0) (ha 0 1)
  · exact (by decide : (3 : BitVec 2) ≠ 1) (hb 1 1)

private def fiveBody : BuildM (wordSignature 2) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let x ← Word.add 0 r
  let v ← Word.xor 1 r
  let c ← Word.shl (← Word.and 0 v) 1
  let y ← Word.xor v c
  pure [[x,y]]

/-- A two-bit carry computed on the masked second input. -/
def five : A2BCircuit 2 := MaskedCircuit.build 1 2 2 1 1 fiveBody

private def seventeenBody : BuildM (wordSignature 3) 3 (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand 2
  let s ← Word.shl r 1
  let p ← Word.add a s
  let q ← Word.add b s
  let u ← Word.and a (← Word.xor b r)
  let v ← Word.and r (← Word.not a)
  let t ← Word.shl (← Word.xor u v) 1
  let x ← Word.xor p (← Word.shl (← Word.and a t) 1)
  let d ← Word.xor (← Word.xor q s) t
  let y ← Word.xor d (← Word.shl (← Word.and b t) 1)
  pure [[x,y]]

/-- Add the same shifted random word to both inputs and correct their carries by XOR. -/
def seventeen : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 seventeenBody

#guard MaskedCircuit.buildOk 1 2 2 1 1 seventeenBody
#guard fastIsPINI seventeen 1
#guard decide (Implements (seventeen.toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3))
  (xorEncoding 2 3) id)

/-- A five-gate conversion in the separate arithmetic class has first-order SNI. -/
theorem five_spec : SeparateArithmetic five ∧ five.size = 5 ∧ five.randCount = 1 ∧
    IsPINIA2B five ∧ IsSNI (five.toGadget (wordInterp 2)) 1 := by
  have s : IsSNI (five.toGadget (wordInterp 2)) 1 :=
    (fastIsSNI_iff _ 1).mp (by decide +kernel)
  have w : five.WellFormed :=
    MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 fiveBody (by decide)
  refine ⟨fun _ => ?_, rfl, rfl, ⟨w, by decide +kernel, s.isPINI_each_order 1⟩, s⟩
  clear s w
  repeat' constructor
  all_goals intro h
  all_goals try contradiction
  exact Or.inl (fun _ _ => rfl)

example : SeparateArithmetic seventeen ∧ seventeen.size = 17 ∧ seventeen.randCount = 1 := by
  refine ⟨fun _ => ?_, rfl, rfl⟩
  repeat' constructor
  all_goals intro h
  all_goals try contradiction
  · exact Or.inl (fun _ _ => rfl)
  · exact Or.inr (fun _ _ => rfl)

end MaskingTest.Review.P1d
