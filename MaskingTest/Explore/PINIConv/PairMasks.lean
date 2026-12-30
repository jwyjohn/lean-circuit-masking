/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIConv.MaskTree
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIConv

open PINIMixed Direct

#guard [0,1].all fun k =>
  let c := pairRecB2A 2 k
  fastIsPINI c 1 && decide (Implements (c.toGadget (wordInterp k))
    (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s)

#guard [0,1].all fun k => fastIsSNI (pairRecB2A 2 k) 1

#guard [0,1,2].all fun k =>
  let c := strongPairB2A 2 k
  fastIsSNI c 1 && fastIsPINI c 1 && decide (Implements (c.toGadget (wordInterp k))
    (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s)

#guard (List.range 6).all fun n => [0,1,3,4,8].all fun k =>
  let c := pairRecB2A n k
  let s := strongPairB2A n k
  let p := n*(n-1)/2
  let j := ksRounds k
  c.size == 20*j*(pairCount n + p) + 7*j*(mass n+n) + 2*n + 3*(n-1) + n^2 &&
  c.randCount == 2*j*(pairCount n + p) + (n-1) + p &&
  decide (c.randCount < (piniRecB2A n k).randCount) == decide (5 ≤ n ∨ n = 4 ∧ 4 ≤ k) &&
  decide (s.randCount < (piniRecB2A n k).randCount) == decide (3 ≤ n) &&
  decide ((piniRecB2A n k).size < s.size) == decide (3 ≤ n)

end Masking.PINIConv
