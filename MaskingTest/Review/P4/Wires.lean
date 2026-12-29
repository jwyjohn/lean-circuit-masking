/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.EvenA2B

/-! # Exact meaning of the retained wire condition -/

open Masking Masking.PINIJoined Masking.PINIConv Masking.PINILimits Cslib.Circuits

namespace MaskingTest.Review.P4

variable {k : ℕ}

example : shiftMask 1#2 = shiftMask 3#2 ∧ (shiftMask 3#2).val >>> 1 = 1#2 ∧
    (1#2 ≠ 3#2) := by decide

/-- Shift invariance is necessary and sufficient for pointwise agreement on matching tapes. -/
theorem retained_iff (b : Body k) (ho : OutputsKept b) :
    ShiftInvariant b.run'.2 ↔
      ∀ (w : KeptWire b.run'.2.size) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k),
        (withEvenMask b ho).wire w x (shiftMask (ρ 0)) =
          (MaskedCircuit.build 1 2 2 1 1 b).wireValue (wordInterp k) x ρ w.val := by
  refine ⟨withEvenMask_wire b ho, ?_⟩
  intro h i _ hn a d r s he
  let w : KeptWire b.run'.2.size :=
    ⟨resolve 3 b.run'.2.size i, fun e => hn (toId_of_resolve e).symm⟩
  let x : Fin 1 → Fin 2 → BitVec k := fun _ => ![a,d]
  have hw (u : BitVec k) :
      (withEvenMask b ho).wire w x (shiftMask u) = Word.valAt b.run'.2 (triple a d u) i := by
    have hv := Word.wire_val (o := 2) b x (fun _ => u) i
    rw [inputs_eq_triple] at hv
    exact (h w x (fun _ => u)).trans hv
  rw [← hw r, ← hw s, show shiftMask r = shiftMask s from Subtype.ext he]

/-- In each conversion the retained tuple records exactly the shifted word at a fixed input. -/
theorem tuple_eq_iff (x : Fin 1 → Fin 2 → BitVec k) (ρ σ : Fin 1 → BitVec k) :
    ((∀ w : KeptWire (evenB2A k).size,
        ((evenB2A k).toGadget (wordInterp k)).wire w.val x ρ =
        ((evenB2A k).toGadget (wordInterp k)).wire w.val x σ) ↔ ρ 0 <<< 1 = σ 0 <<< 1) ∧
    ((∀ w : KeptWire (evenA2B k).size,
        ((evenA2B k).toGadget (wordInterp k)).wire w.val x ρ =
        ((evenA2B k).toGadget (wordInterp k)).wire w.val x σ) ↔ ρ 0 <<< 1 = σ 0 <<< 1) := by
  simp only [← reducedB2A_wire, ← reducedA2B_wire]
  constructor
  · constructor
    · intro h
      specialize h (maskWire (by rw [evenB2A_size]; decide))
      rw [reducedB2A_mask, reducedB2A_mask] at h
      exact h
    · intro h w
      rw [show shiftMask (ρ 0) = shiftMask (σ 0) from Subtype.ext h]
  · constructor
    · intro h
      specialize h (maskWire (by rw [evenA2B_size_all]; omega))
      rw [reducedA2B_mask, reducedA2B_mask] at h
      exact h
    · intro h w
      rw [show shiftMask (ρ 0) = shiftMask (σ 0) from Subtype.ext h]

end MaskingTest.Review.P4
