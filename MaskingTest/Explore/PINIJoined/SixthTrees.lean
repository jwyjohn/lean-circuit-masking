/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.TreeOrders
import Masking.Explore.PINIConv.MaskPrice
import Masking.Explore.PINIConv.PairB2A
import Masking.Explore.PINIMixed.RobustCsaB2A

namespace Masking.PINIJoined
open PINIConv PINIMixed

#guard (List.range 6).all fun n => [0,1,2,4,8].all fun k =>
  let a := balancedPairA2B n k
  let b := strongPairA2B n k
  let c := strongPairB2A n k
  let d := piniRecB2A n k
  a.size == b.size && a.randCount == b.randCount &&
    d.size ≤ c.size && c.randCount ≤ d.randCount &&
    d.size ≤ (pairRecB2A n k).size && (pairRecA2B n k).randCount ≤ a.randCount

#eval [2,3,4,5,6,8].map fun n =>
  (n, (piniRecB2A n 8).randCount, (pairRecB2A n 8).randCount,
    (strongPairB2A n 8).randCount, csaMaskWords n 8)

end Masking.PINIJoined
