/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.StrongGates
import Masking.Explore.PINILimits.GateTransfer
import Masking.Explore.PINILimits.Seven
import Masking.Explore.PINIConv.StrongPair

namespace Masking.PINIJoined
open PINIConv PINILimits A2BCostAlt

#guard (seqCircuit thirteen (addRefreshTwo 3) (addRefreshTwo_wellFormed 3)).size == 15
#guard twentyThree.size == 23
#guard (List.range 15).all fun i =>
  let k := i+3
  let u := Reuse.gates k + 2
  let candidates := [goubinA2BOneRand k, evenA2B k, logA2B k, cgvA2B 2 k,
    ksCgvA2B 2 k, recA2B 2 k, xorRecA2B 2 k, piniRecA2B 2 k, sparseRecA2B 2 k,
    strongSparseA2B 2 k, pairRecA2B 2 k, strongPairA2B 2 k]
  candidates.all (fun c => c.countOps outsideBinary > 0 &&
    c.countOps arithmetic == (if c.randCount == 4 && c.size == (logA2B k).size then 2 else 0) &&
    (u < c.size || (c.size == 5*k+5 && k ≤ 7)))

#eval (List.range 7).map fun i =>
  let k := i+3
  (k, Reuse.gates k+2,(evenA2B k).size,(goubinA2BOneRand k).size,
    (logA2B k).size,(sparseRecA2B 2 k).size)

end Masking.PINIJoined
