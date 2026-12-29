/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Privacy

/-!
# Small word tapes and canonical output laws
-/

namespace Masking.PINIModQ

private def reduce (q : ℕ) [NeZero q] (x : BitVec 3) : Fin q :=
  ⟨x.toNat % q, Nat.mod_lt _ (NeZero.pos q)⟩

#guard (List.finRange 3).map (count (reduce 3)) == [3, 3, 2]
#guard !(decide (IsUniform (reduce 3)))
#guard IsUniform (reduce 4)

private def headCounts (s : Fin 3) : List ℕ :=
  (List.finRange 3).map (count (fun x : BitVec 3 => s - reduce 3 x))

#guard headCounts 0 == [3, 2, 3]
#guard headCounts 1 == [3, 3, 2]

example : ¬ (3 ∣ 2 * 2 ^ (3 * 2)) := by decide
example : 4 ∣ 2 ^ (3 * 2) := by decide

end Masking.PINIModQ
