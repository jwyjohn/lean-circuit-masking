/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ResidueMinimum

namespace Masking.PINIModQ

example : Fintype.card (Fin 1 → Fin 3) = 3 := by simp

example : IsLeast {r : ℕ | ∃
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec 2) (Fin r → Fin 3) (Fin 2)),
    CorrectB2AQ 3 G ∧ IsNI G 1} 1 := by
  exact oneResidueB2AQ_minimum 2 3 (by decide) (by decide)

end Masking.PINIModQ
