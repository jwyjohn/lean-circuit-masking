/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Trit
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ

#guard (List.range 3).all fun i => (List.range 3).all fun j => (List.range 3).all fun z =>
  (Trit.plus (Trit.plus (BitVec.ofNat 2 i) (BitVec.ofNat 2 j)) (BitVec.ofNat 2 z)).toNat ==
    (i+j+z)%3

private def tritCheck (x : Fin 3 → Fin 3) (b : ℕ) : Bool :=
  let row := FastCheck.execute threeTrits (wordInterp 2)
    (fun _ j => BitVec.ofNat 2 (x j).val) (fun i => BitVec.ofNat 2 (b*(i.val+1)))
  (xorSum fun j => row.read (threeTrits.out 0 j)).toNat == (∑ j, (x j).val) % 3

#guard (threeTrits.size, threeTrits.randCount) == (276,8)
#guard (List.range 4).all fun b => decide (∀ x, tritCheck x b)

example : blockBits 3329 = 12 ∧ blockBits 8380417 = 23 := by decide

end Masking.PINIModQ
