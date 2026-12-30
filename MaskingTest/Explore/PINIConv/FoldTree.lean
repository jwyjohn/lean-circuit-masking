/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.FoldStrong
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIConv

#guard [0,1,2].all fun k =>
  let c := balancedPairA2B 2 k
  fastIsSNI c 1 && fastIsPINI c 1 && decide (Implements (c.toGadget (wordInterp k))
    (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)

#guard fastIsSNI (FoldTree.circuit 2 1) 2

#guard [1,2,3,4,5,6,7,8,9].all fun m =>
  tableDepth (FoldTree.circuit m 8) (fun _ => 1) == Nat.clog 2 m + 1

#eval [1,4].map fun k => (k,[2,3,4].map fun n =>
  (n,[pairRecA2B n k,strongPairA2B n k,balancedPairA2B n k].map fun c =>
    tableDepth c (fun _ => 1)))

end Masking.PINIConv
