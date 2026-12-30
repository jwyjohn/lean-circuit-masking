/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TritStage
public import Masking.Explore.PINIJoined.IntervalPaths

/-!
# Three trits with three random words

The two-share stage spends one word. The three-share stage spends two.
Erasure preserves the function and the random tape.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline

namespace TritRows

/-- The two-share output reconstructs the first trit sum. -/
theorem first (x : Input 1) (r : Tape 2 1) :
    (stage 1).run x r 0 0 ^^^ (stage 1).run x r 0 1 = Trit.plus (x 0 0) (x 0 1) := by
  change (part (x 0 0) (x 0 1) ^^^ r 0) ^^^ (x 0 1 ^^^ xorSum r) = _
  simp [xorSum_succ,part,BitVec.xor_assoc]

/-- The three-share stage adds the last input to the reconstructed pair. -/
theorem next (x : Input 2) (r : Tape 2 2) (i : Fin 1) :
    xorSum ((stage 2).run x r i) = Trit.plus (x 0 0 ^^^ x 0 1) (x 0 2) := by
  rw [xorSum_succ,xorSum_two]
  change (part (x 0 0) (x 0 2) ^^^ r 0) ^^^
    ((part (x 0 1) (x 0 2) ^^^ r 1) ^^^ (x 0 2 ^^^ xorSum r)) = _
  rw [xorSum_two]
  exact two _ _ _ _ _

/-- The last share waits during the two-share stage. -/
@[irreducible] def three : Box 3 2 1 1
    (fun x _ => Trit.plus (Trit.plus (x 0 0) (x 0 1)) (x 0 2)) 273 33 3 4 := by
  let R := Box.delay 1 2 (0 : Fin 1) 2
  let A := (stage 1).adjacent R.stage (stage_refl _) (fun _ _ _ => trivial) R.depth.symm
  refine ⟨A.seq (stage 2),?_,rfl,rfl,rfl,rfl⟩
  intro x r i
  let z := splitTape A.r (stage 2).r r
  let t := splitTape (stage 1).r R.stage.r z.1
  refine (next (A.run x z.1) z.2 i).trans ?_
  have h := first (Stage.restrict (Fin.castAdd 1) x) t.1
  have g := R.correct (Stage.restrict (Fin.natAdd 2) x) t.2 0
  simp [xorSum_succ,dec] at g
  exact congrArg₂ Trit.plus h g

private theorem value (x : Input 2) (hx : ResidueShares 3 (x 0)) :
    (Trit.plus (Trit.plus (x 0 0) (x 0 1)) (x 0 2)).toNat = (∑ j, (x 0 j).toNat)%3 := by
  have e := Trit.plus_val _ _ (hx 0) (hx 1)
  rw [Trit.plus_val _ _ (e.trans_lt (Nat.mod_lt _ (by decide))) (hx 2),e,Nat.mod_add_mod]
  simp [Fin.sum_univ_succ,add_assoc]

end TritRows

/-- One registered ternary converter on three two-bit inputs. -/
abbrev robustThreeTrits : RegisteredConversion 3 2 := TritRows.three.stage.indexedCircuit

/-- The new converter supports all orders with its actual register marks. -/
theorem robustThreeTrits_spec (t : ℕ) :
    let c := robustThreeTrits
    let g := c.toGadget (regInterp (wordInterp 2))
    c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
      CorrectA2BQ 3 g ∧ IsRobustPINI g c.glitchExt t ∧
      c.size = 273 ∧ c.regCount = 33 ∧ c.randCount = 3 ∧ c.depth regCost = 4 := by
  let a := TritRows.three
  refine ⟨a.stage.valid.1,a.stage.valid.2,Stage.indexMarks_eq _,?_,?_⟩
  · intro x r hx
    have v := (congrArg xorSum (a.stage.output x r 0)).trans (a.correct x r 0)
    exact (congrArg BitVec.toNat v).trans (TritRows.value x hx)
  · rw [robustThreeTrits,Stage.indexedCircuit_eq]
    exact ⟨a.stage.secure t,a.cost (by decide) (by decide)⟩

/-- Erase the 33 register operations. -/
def threeWordTrits : Rec.Circuit 3 2 := eraseRegisters robustThreeTrits

/-- The ordinary program uses 240 gates and three two-bit words. -/
theorem threeWordTrits_spec (t : ℕ) :
    let c := threeWordTrits
    c.WellFormed ∧ c.Complete ∧ CorrectA2BQ 3 (c.toGadget (wordInterp 2)) ∧
      IsPINI (c.toGadget (wordInterp 2)) t ∧ c.size = 240 ∧ c.randCount = 3 := by
  obtain ⟨f,c,m,h,s,g,r,w,_⟩ := robustThreeTrits_spec t
  obtain ⟨v,e⟩ := eraseRegisters_valid _ ⟨f,c⟩
  obtain ⟨u,l⟩ := eraseRegisters_cost _ m
  refine ⟨v,e,?_,eraseRegisters_isPINI s,?_,l.trans w⟩
  · unfold threeWordTrits CorrectA2BQ
    rw [PINIJoined.erased_output]
    exact h
  · unfold threeWordTrits
    omega

/-- At order two the least number of two-bit words is two or three. -/
theorem three_trit_word_bounds :
    ∃ w, IsLeast (wordCostsQ 2 2 3 2) w ∧ 2 ≤ w ∧ w ≤ 3 := by
  obtain ⟨w,m,h,_⟩ := three_trit_interval
  obtain ⟨f,_,c,s,_,r⟩ := threeWordTrits_spec 2
  exact ⟨w,m,h,m.2 (show 3 ∈ wordCostsQ 2 2 3 2 from ⟨_,f,c,s,r⟩)⟩

end Masking.PINIModQ
