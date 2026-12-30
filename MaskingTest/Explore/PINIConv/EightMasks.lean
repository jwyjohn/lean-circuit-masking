/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.MaskPrice

namespace Masking.PINIConv

private def exactCosts (k g w s t : ℕ) : Prop :=
  (pairRecB2A 8 k).size = g ∧ (pairRecB2A 8 k).randCount = w ∧
  (strongPairB2A 8 k).size = s ∧ (strongPairB2A 8 k).randCount = t

example : exactCosts 32 8421 755 6241 782 ∧ exactCosts 64 10085 899 7473 932 := by
  constructor <;> unfold exactCosts <;>
    rw [(pairRecB2A_cost _ _).1,(pairRecB2A_cost _ _).2,(strongPairB2A_cost _ _).1,
      (strongPairB2A_cost _ _).2,(pairRecA2B_cost _ _).1,(pairRecA2B_cost _ _).2] <;>
    decide +kernel

end Masking.PINIConv
