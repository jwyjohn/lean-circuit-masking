/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.PrefixDomain
import Masking.Explore.PINIConv.PairParity

namespace Masking.PINIConv

open PINILimits

example : PrefixTape.total (Grid.data 2 1 (1 : BitVec 2) 1) 1 = 2 ∧
    PrefixTape.total (Grid.data 2 1 (1 : BitVec 2) 1) 2 = 1 := by decide

example : PrefixTape.StoresPrefixes ((piniRecA2B 3 1).toGadget (wordInterp 1)) ∧
    ¬ PrefixTape.StoresPrefixes ((piniRecA2B 3 2).toGadget (wordInterp 2)) :=
  ⟨(piniRecA2B_storesPrefixes_iff 2 1).mpr (by decide),
    fun h => absurd ((piniRecA2B_storesPrefixes_iff 2 2).mp h) (by decide)⟩

example : PrefixTape.StoresPrefixes ((sparseRecA2B 2 32).toGadget (wordInterp 32)) ∧
    ¬ PrefixTape.StoresPrefixes ((sparseRecA2B 3 2).toGadget (wordInterp 2)) :=
  ⟨(sparseRecA2B_storesPrefixes_iff 1 32).mpr (by decide),
    fun h => absurd ((sparseRecA2B_storesPrefixes_iff 2 2).mp h) (by decide)⟩

example : ¬ IsSNI ((pairRecA2B 2 2).toGadget (wordInterp 2)) 1 := by
  rw [pairRecA2B_isSNI_iff]
  decide

end Masking.PINIConv
