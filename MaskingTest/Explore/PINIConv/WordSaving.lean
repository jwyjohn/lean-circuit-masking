/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.WordSaving
import Masking.Tools.FastCheck.Decide

/-!
# Tape counts before and after removing the registers
-/

namespace Masking.PINIConv

open PINIMixed

#guard (List.range 7).all fun n => [0, 1, 2, 3, 4, 8, 32].all fun k =>
  3 * (robustRecA2B n k).randCount == 2 * (piniRecA2B n k).randCount

#guard [0, 1, 2, 3].all fun k =>
  let c := pairRecA2B 2 k
  fastIsPINI c 1 && decide (Implements (c.toGadget (wordInterp k))
    (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 8, 32].all fun k =>
  let c := pairRecA2B n k
  let r := ksRounds k
  c.size == 20 * r * Direct.pairCount n + 7 * r * Direct.mass n &&
    c.randCount == 2 * r * Direct.pairCount n

end Masking.PINIConv
