/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Compression

namespace Masking.PINIModQ

private def trial (k n q s : ℕ) : Nat :=
  let v := fun i => BitVec.ofNat k s - BitVec.ofNat k (i*q)
  ((List.range (n-1)).foldl (fun a i =>
    a ^^^ (v i ^^^ (if (v (i+1)).msb then v i else v (i+1)))) (v 0)).toNat

#guard (List.range 8).all fun k => (List.range 9).all fun n =>
  (List.range 18).all fun q => 2*n*(q+1) > 2^k || q+1 > 2^k ||
    (List.range ((n+1)*q+1)).all fun s => trial k (n+1) (q+1) s == s%(q+1)

#guard trial 3 3 3 0 == 7
#guard trial 4 3 3 6 == 0

end Masking.PINIModQ
