/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.MaskPrice
import Masking.Explore.PINIConv.StrongCosts
import Masking.Explore.PINIConv.ExactDepth

namespace Masking.PINIConv

private def costs (n k : ℕ) :=
  [piniRecA2B n k, sparseRecA2B n k, strongSparseA2B n k, pairRecA2B n k, strongPairA2B n k,
    piniRecB2A n k, pairRecB2A n k, strongPairB2A n k].map fun c => (c.size,c.randCount)

#eval [32,64].map fun k => (k,[2,3,4].map fun n => (n,costs n k))

private def depths (n k : ℕ) :=
  [recA2B n k, xorRecA2B n k, piniRecA2B n k, sparseRecA2B n k,
    piniRecB2A n k, pairRecA2B n k, strongPairA2B n k].map fun c =>
      tableDepth c (fun _ => 1)

#eval [1,4,8].map fun k => (k,[2,3].map fun n => (n,depths n k))

end Masking.PINIConv
