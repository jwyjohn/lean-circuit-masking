/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectLimit
import Masking.Explore.PINIConv.StrongPair
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIConv

example (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((piniRecA2B 3 k).toGadget (wordInterp k)) 2 ∧
    ¬ IsSNI ((sparseRecA2B 3 k).toGadget (wordInterp k)) 2 := by
  rw [show 2 = 3 - 1 by decide, piniRecA2B_isSNI_iff, sparseRecA2B_isSNI_iff]
  omega

#guard ([0,1,2,3].map fun k => fastIsSNI (pairRecA2B 2 k) 1) == [true,false,false,false]

#guard [0,1,2].all fun k =>
  fastIsSNI (strongPairA2B 2 k) 1 && fastIsSNI (strongSparseA2B 2 k) 1 &&
  fastIsSNI (recA2B 2 k) 1 && fastIsSNI (xorRecA2B 2 k) 1

end Masking.PINIConv
