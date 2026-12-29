/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.Table
import Masking.Explore.PINIConv.EvenB2A
import Masking.Explore.A2BCost.Small

/-!
# Compiled checks of conversion costs
-/

namespace Masking.PINIJoined

open PINIConv

#guard [oneWordB2A 2, goubinB2AOneRand 2, goubinA2BOneRand 2, evenB2A 2, logA2B 2].map
  (·.randCount) == [1, 1, 1, 1, 4]

#guard (List.range 4).all fun k => fastIsPINI (a2bWires k) 1
#guard [0,1].all fun k =>
  let c := a2bWires k
  c.size == 0 && c.randCount == 0 &&
    decide (Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) fun s => s) &&
    decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) fun s => s)

#guard fastIsPINI (a2bTwoBit.circuit 2) 1
#guard ((a2bTwoBit.circuit 2).size, (a2bTwoBit.circuit 2).randCount) == (4,1)
#guard [2,3,4,8,16,32,64].all fun k =>
  min (goubinA2BOneRand k).size (logA2B k).size == min (5 * k + 5) (28 * ksRounds k - 1)

#guard (List.range 5).all fun n =>
  let k := n + 1
  let b := (bczB2A (n + 1) k).randCount
  let c := (coronB2A (n + 1) k).randCount
  let a := (cgvA2B (n + 1) k).randCount
  if n == 0 then b == 0 && c == 0 && a == 0
  else n < b && b ≤ c && n < a && b - n == 3 * 2 ^ n - (2 * n + 3) &&
    c - n == 3 * 2 ^ (n + 1) - (4 * n + 7) &&
    a - n == n * (n + k * ((n + 1) * n / 2))

end Masking.PINIJoined
