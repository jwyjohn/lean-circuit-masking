/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.DirectWords
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIMixed.MaskDirect
import Masking.Explore.PINIModQ.Minimum

namespace Masking.PINIJoined
open PINIConv PINILimits PINIMixed PINIModQ

#guard [3,4,5].all fun n => [2,3,4,8].all fun k =>
  let a := (pairRecA2B n k).randCount
  let b := (robustRecB2A n k).randCount
  let d := n-1
  d - d/k ≤ a && a < directA n k && a ≤ (strongPairA2B n k).randCount &&
    a == (robustRecA2B n k).randCount && d-d/k ≤ min (directB n k) b &&
    (decide (b < (piniRecB2A n k).randCount) == (n ≥ 5 || (n == 4 && k ≥ 4)))

#guard (List.range 4).all fun k => (List.range (2^k)).all fun i =>
  let q := i+1
  let r := (minRandA2BQ k q).randCount
  r == (minRandRobustA2BQ k q).randCount &&
    ((r != (if 2 ≤ k then 1 else 0)) == (k ≥ 2 && q ≤ 2))

end Masking.PINIJoined
