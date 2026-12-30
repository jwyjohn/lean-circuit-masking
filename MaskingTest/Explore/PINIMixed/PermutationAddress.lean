/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.PermutationAddress

/-! Two addresses for additive and XOR masks at small widths. -/

namespace MaskingTest.PINIMixed.PermutationAddress

private def check (k : ℕ) (inv : BitVec k → BitVec k → BitVec k) :=
  let shift (x r b : BitVec k) := (x ^^^ b)-b-((x ^^^ inv r b)-inv r b)
  let moves (x : BitVec k) := Finset.univ.image fun r => (shift x r 0,shift x r 2)
  let a := moves 1
  let b := moves 2
  decide (((2,2) ∈ a ∨ ((2,0) ∈ a ∧ (0,2) ∈ a)) ∧ ((4,0) ∈ b ∨ (4,-4) ∈ b))

#guard [3,4,5,6,7,8].all fun k =>
  check k (· ^^^ ·) && check k (fun r b => b-r)

example : IsEmpty (Masking.PINIMixed.Pipeline.Permuted.Format 5 (BitVec 12)
    (BitVec 5) (BitVec 5)) :=
  ⟨fun g => (by decide : ¬ 5 ≤ 4) g.width_le_four⟩

end MaskingTest.PINIMixed.PermutationAddress
