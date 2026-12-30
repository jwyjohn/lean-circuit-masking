/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Triangular
import Masking.LowerBounds.Refresh.Uniformity

/-! Test the difference between prefix support and a uniform output law. -/

namespace MaskingTest.Review.P1d

open Masking Masking.PINILimits Masking.PINILimits.PrefixTape

variable {n k : ℕ} {R W : Type}

/-- Give one tape a second preimage. -/
def duplicate (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W) (r : R) :
    Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) (Option R) W where
  wire w x s := G.wire w x (s.getD r)
  out := G.out

/-- All prefix equations and simultaneous matching survive duplication. -/
theorem duplicate_stores {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}
    (h : StoresPrefixes G) (r : R) : StoresPrefixes (duplicate G r) := by
  obtain ⟨w,hw,hm,hc⟩ := h
  refine ⟨w, hw, ?_, fun x s j => hc x (s.getD r) j⟩
  intro i x y hxy s
  obtain ⟨u,hu⟩ := hm i x y hxy (s.getD r)
  exact ⟨some u,hu⟩

/-- A valid three-share prefix record can use nine equiprobable tape values.
No Boolean function of this tape is uniform. -/
theorem nine_tapes :
    (∃ G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec 2) (Option (Tape 2 2)) (Fin 3 × Fin 3),
      StoresPrefixes G) ∧ Fintype.card (Option (Tape 2 2)) = 9 ∧
    ∀ b : Option (Tape 2 2) → Bool, ¬ IsUniform b := by
  have count : Fintype.card (Option (Tape 2 2)) = 9 := by
    rw [Fintype.card_option, tape_card]
    decide
  refine ⟨⟨_, duplicate_stores (triangular_stores 2 2) (fun _ _ => ⟨0,rfl⟩)⟩, count, ?_⟩
  intro b hb
  have h := hb.card_dvd
  rw [count, Fintype.card_bool] at h
  exact (by decide : ¬ 2 ∣ 9) h

end MaskingTest.Review.P1d
