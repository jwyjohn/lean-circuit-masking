import Masking

open Masking

namespace Masking.PINIConv

open PINIMixed

private def costsA (n k : ℕ) :=
  [erasedCsaA2B n k, strongCsaA2B n k, strongSparseA2B n k, strongPairA2B n k].map
    fun c => (c.size, c.randCount)

private def costsB (n k : ℕ) :=
  [erasedCsaB2A n k, strongCsaB2A n k, pairRecB2A n k, strongPairB2A n k].map
    fun c => (c.size, c.randCount)

#eval [8,32].map fun k => (k, [2,3,4,8].map fun n => (n, costsA n k, costsB n k))

end Masking.PINIConv
