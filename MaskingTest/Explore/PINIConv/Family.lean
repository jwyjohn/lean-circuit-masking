/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.StrongPair
import Masking.Tools.FastCheck.Decide

/-!
# Prices of all eight arithmetic to Boolean candidates
-/

namespace Masking.PINIConv

private def checkPrices (n k : ℕ) :=
  let c := cgvA2B n k
  let s := sparseRecA2B n k
  let q := pairRecA2B n k
  let candidates := [ksCgvA2B n k, recA2B n k, xorRecA2B n k, strongSparseA2B n k,
    piniRecA2B n k, s, q]
  candidates.foldl (fun t x => (min t.1 x.size, min t.2 x.randCount)) (c.size,c.randCount) ==
    (min c.size s.size, min c.randCount q.randCount)

#guard (List.range 5).all fun n => [0, 1, 2, 3, 4, 8, 16].all (checkPrices n)

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 8, 16].all fun k =>
  let s := strongPairA2B n k
  ((s.randCount < (piniRecA2B n k).randCount) == (3 ≤ n ∨ (2 ≤ n ∧ 4 ≤ k))) &&
  ((s.randCount < (strongSparseA2B n k).randCount) == (2 ≤ n))

#guard [0, 1, 2].all fun k =>
  let c := strongPairA2B 2 k
  fastIsSNI c 1 && decide (Implements (c.toGadget (wordInterp k))
    (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)

#guard [piniRecA2B 4 32, sparseRecA2B 4 32, strongSparseA2B 4 32,
    pairRecA2B 4 32, strongPairA2B 4 32].map (fun c => (c.size,c.randCount)) ==
  [(779,120),(775,120),(787,126),(1080,80),(1092,86)]

end Masking.PINIConv
