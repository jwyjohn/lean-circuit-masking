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

#guard [csaDepth 2 8, csaDepth 3 8, csaDepth 4 8, csaDepth 8 8] == [8, 10, 12, 16]
#guard [csaMaskDepth 2 8, csaMaskDepth 3 8, csaMaskDepth 4 8, csaMaskDepth 8 8] ==
  [11, 13, 15, 19]
#guard [csaDepth 2 32, csaDepth 3 32, csaDepth 4 32, csaDepth 8 32] == [12, 14, 16, 20]
#guard [csaMaskDepth 2 32, csaMaskDepth 3 32, csaMaskDepth 4 32, csaMaskDepth 8 32] ==
  [15, 17, 19, 23]


end Masking.PINIConv
