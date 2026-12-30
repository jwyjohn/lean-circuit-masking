/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Minima
import Masking.Explore.PINILimits.SmallUpper
import Masking.Explore.PINIConv.Price

namespace Masking.PINIJoined

open PINIConv PINILimits

#guard (List.range 64).all fun i =>
  let k := i+3
  let g := A2BCostAlt.Reuse.gates k + 2
  let s := (sparseRecA2B 2 k).size
  g < s && g < 28*ksRounds k-1 && s == 24*ksRounds k+4 &&
    (strongSparseA2B 2 k).size == s+2 &&
    (if k < 8 then g == 5*k+5 else g < 5*k+5)

#guard (addRefreshTwo 1).size == 2 && (addRefreshTwo 1).randCount == 1
#guard (seqCircuit fifteen (addRefreshTwo 3) (addRefreshTwo_wellFormed 3)).size == 17

end Masking.PINIJoined
