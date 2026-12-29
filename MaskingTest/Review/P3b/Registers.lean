/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.BitRegisters
import Masking.Explore.PINIMixed.RegisteredB2A

/-!
# Outputs, costs and actual register boundaries
-/

namespace MaskingTest.Review.P3b

open Masking Masking.PINIMixed Cslib.Circuits

/-- Both shares of the registered conversion on the given tape. -/
theorem registered_outputs (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((oneRandRobustB2A k).toGadget (regInterp (wordInterp k))).output x ρ 0 =
      ![(x 0 0 ^^^ x 0 1) - (x 0 1 ^^^ ρ 0), x 0 1 ^^^ ρ 0] :=
  (Registered.BitB2A.design k).output x ρ

/-- Saving one declared word costs one extra stage and additional gates and registers. -/
theorem registered_costs (k : ℕ) :
    let a := oneRandRobustB2A k
    let b := robustB2A k
    a.randCount + 1 = b.randCount ∧ a.size = b.size + 2 + 8 * (k - 1) ∧
      a.regCount = b.regCount + 1 + 3 * (k - 1) ∧ latency a = latency b + 1 := by
  dsimp only
  obtain ⟨g,r,l,w⟩ := oneRandRobustB2A_cost k
  obtain ⟨g',r',l',w'⟩ := robustB2A_cost k
  omega

example (k : ℕ) (j : Fin (oneRandRobustB2A k).size) :
    (oneRandRobustB2A k).isReg j = ((oneRandRobustB2A k).program.lines j).op.isReg :=
  isRegGate_eq _ j

private def cones (k : ℕ) : Bool :=
  let c := oneRandRobustB2A k
  let view (w : Option (Wire c.inputCount c.size)) :=
    (c.glitchExt w).image fun z => match z with
      | none => 0
      | some (.input i) => 1 + i.val
      | some (.gate i) => 1 + c.inputCount + i.val
  let gate (i : ℕ) := 1 + c.inputCount + i
  let base (i : ℕ) := if i = 0 then 6 else 5 + 8 * i
  let positions := Finset.range (max 1 k)
  let marks := insert 1 (positions.biUnion fun i =>
    {base i + 2, base i + 4, base i + 6})
  c.inputCount == 3 &&
    (List.finRange c.size).all (fun j => c.isReg j == decide (j.val ∈ marks)) &&
    view (c.out 0 0) == positions.image (fun i => gate (base i + 6)) &&
    view (c.out 0 1) == {2, 3} &&
    (List.range (max 1 k)).all fun i =>
      let b := base i
      if h : b + 5 < c.size then
        view (some (.gate ⟨b+5,h⟩)) == {gate (b+2), gate (b+4)}
      else false

#guard [0,1,2,3,4,8,32].all cones

end MaskingTest.Review.P3b
