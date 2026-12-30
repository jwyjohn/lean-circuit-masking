/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.DirectOutput
import Masking.Tools.FastCheck.Decide

/-!
# Budget inequalities along the right subtree
-/

namespace Masking.PINIConv

#guard (List.range 65).all fun n => (List.range (n+1)).all fun p =>
  let a := n/2
  let b := n-a
  let s := (List.range n).filter fun i => a ≤ i ∧ i+p+1 < n
  (s.isEmpty || p+s.length < b) && s.all (fun i => i-a+p+1 < b)

#guard [0, 1, 2, 3].all fun k =>
  fastIsSNI (piniRecA2B 2 k) 1 && fastIsSNI (sparseRecA2B 2 k) 1

end Masking.PINIConv
