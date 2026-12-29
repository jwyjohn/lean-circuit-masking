/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisterMin
import MaskingTest.Explore.PINIMixed.Robust

/-! # The marking premise in the two-register theorem -/

namespace MaskingTest.Review.P3c

open Masking Masking.PINIMixed Cslib.Circuits

private def emit {g : ℕ} (p : Registered.Prog 2 1 g) (op : Bin) (a b : Wire 3 g) :
    Registered.Prog 2 1 (g + 1) :=
  p.gate ⟨.gate (op.toOp 2), fun i => if i.val = 0 then a else b⟩

/-- Mark the second binary operation. The flag selects the A2B direction. -/
abbrev marked (a : Bool) : RegConversion 2 where
  size := 4
  inputCount := 3
  randCount := 1
  src := ![.inl (0,0), .inl (0,1), .inr 0]
  program :=
    let p := emit .empty (if a then .xor else .add) (.input 0) (.input 2)
    let q := emit p (if a then .add else .xor) (.gate 0) (.input 1)
    let s := emit q (if a then .add else .xor) (.input 1) (.input 2)
    emit s (if a then .xor else .sub) (.input 1) (.gate 2)
  out _ j := some (.gate (if j = 0 then 1 else 3))
  isReg j := j == 1

private abbrev bit := BitVec 2
private abbrev W := Option (Wire 3 4)
private abbrev G (a : Bool) : Gadget (Fin 1) (Fin 1) 2 2 bit (Fin 1 → bit) W :=
  (marked a).toGadget (regInterp (wordInterp 2))

#guard [false,true].all fun a =>
  PINIMixed.Robust.robustOne (regInterp (wordInterp 2)) (marked a)
#guard decide (Implements (G true) (addEncoding 2 bit) (xorEncoding 2 2) id)
#guard decide (Implements (G false) (xorEncoding 2 2) (addEncoding 2 bit) id)

private def localSet (j : Fin 2) : Finset W :=
  {none, some (.input (Fin.castSucc j)), some (.input 2)}

private def joint : Finset W := {some (.gate 1)}

private theorem localSim (a : Bool) (j : Fin 2) :
    Simulatable ((G a).obs (localSet j)) (fun _ => {j}) := by
  refine simulatable_of_pointwise fun x y h r => funext fun ⟨w,hw⟩ => ?_
  simp only [localSet, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · rfl
  · have e := h 0 j (Finset.mem_singleton_self _)
    fin_cases j <;> exact e
  · rfl

private def signal (a : Bool) (x y r : bit) :=
  if a then (x ^^^ r) + y else (x + r) ^^^ y

private theorem jointSim (a : Bool) :
    Simulatable ((G a).obs joint) (fun _ => {0}) := by
  let f := fun (u : Registered.Run 2 1) (_ : Fin 1) => signal a u.x u.y (u.ρ 0)
  have inj : ∀ x y, Function.Injective (fun r => f ⟨x,y,r⟩) := by
    intro x y r s h
    have e : signal a x y (r 0) = signal a x y (s 0) := congrFun h 0
    funext i
    rw [Subsingleton.elim i 0]
    exact (show ∀ b : Bool, ∀ x y r s : bit, signal b x y r = signal b x y s → r = s
      by decide) a x y _ _ e
  intro x y h
  obtain ⟨e,he⟩ := Registered.matchTuple f inj 0 (x 0 0) (x 0 1) (y 0 0) (y 0 1)
    (h 0 0 (Finset.mem_singleton_self _))
  refine sameDist_of_equiv e fun r => funext fun ⟨w,hw⟩ => ?_
  obtain rfl := Finset.mem_singleton.mp hw
  have eq := congrFun (he r) 0
  cases a <;> exact eq.symm

private theorem secure (a : Bool) (t : ℕ) : IsRobustPINI (G a) (marked a).glitchExt t := by
  apply IsRobustPINI.all_orders _ t
  apply isRobustPINI_one_iff.mpr
  constructor
  · have cover : ∀ b : Bool, ∀ w : W,
        (marked b).glitchExt w ⊆ localSet 0 ∨ (marked b).glitchExt w ⊆ localSet 1 ∨
        (marked b).glitchExt w ⊆ joint := by
      rintro b (_ | (i | i))
      · exact .inl (by cases b <;> decide)
      · fin_cases i <;> cases b <;> decide
      · fin_cases i <;> cases b <;> decide
    intro w
    rcases cover a w with h | h | h
    · exact ⟨{0}, by simp, (localSim a 0).restrict_obs h⟩
    · exact ⟨{1}, by simp, (localSim a 1).restrict_obs h⟩
    · exact ⟨{0}, by simp, (jointSim a).restrict_obs h⟩
  · intro j
    rw [Gadget.outWiresAt, Gadget.outWires, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.singleton_product_singleton, Finset.image_singleton, Finset.singleton_biUnion]
    fin_cases j
    · exact (jointSim a).restrict_obs (by cases a <;> decide)
    · exact (localSim a 1).restrict_obs (by cases a <;> decide)

/-- Without the mark equation, one mark and zero register operations suffice at width two. -/
theorem mark_premise (a : Bool) (t : ℕ) :
    let c := marked a
    let X := xorEncoding 2 2
    let A := addEncoding 2 (BitVec 2)
    let g := c.toGadget (regInterp (wordInterp 2))
    c.WellFormed ∧ c.Complete ∧ c.isReg ≠ isRegGate c.program ∧ c.regCount = 1 ∧
    latency c = 0 ∧ Implements g (if a then A else X) (if a then X else A) id ∧
    IsRobustPINI g c.glitchExt t := by
  refine ⟨fun _ _ => ?_, ?_, ?_, ?_, ?_, ?_, secure a t⟩
  · rfl
  · rintro (⟨i,j⟩ | r)
    · fin_cases i
      fin_cases j
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · fin_cases r
      exact ⟨2,rfl⟩
  · intro h
    have e := congrFun h 1
    cases a <;> contradiction
  · cases a <;> decide
  · cases a <;> decide
  · cases a <;> decide

end MaskingTest.Review.P3c
