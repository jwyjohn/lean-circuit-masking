/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Compact
import Masking.Explore.PINIJoined.CarryAdd
import Masking.LowerBounds.Refresh.ThreeShares
import Masking.Explore.Refresh4.Ring

/-!
# Cost checks for compact addition and alternative input refreshes
-/

namespace Masking.PINIJoined

private def costs (n k : ℕ) : ℕ × ℕ :=
  ((compactAdd n k).size, (compactAdd n k).randCount)

#guard costs 2 32 == (124, 15)
#guard costs 3 32 == (291, 45)
#guard costs 4 64 == (632, 108)

#guard (List.range 6).all fun n =>
  ((List.range 20) ++ [31, 32, 33, 34, 64, 65, 66]).all fun k =>
    let c := compactAdd n k
    let a := carryAdd n k
    decide (c.size < a.size ↔ 2 ≤ n ∧ 8 ≤ k) &&
    decide (c.randCount < a.randCount ↔ 2 ≤ n ∧ 13 ≤ k) &&
    decide (c.size ≤ 7 * n ^ 2 * (Nat.clog 2 k + 1))

private def saves {n k : ℕ}
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (h : c.WellFormed) (d : ℕ) : Bool :=
  let a := compactAfter c h
  a.size + 2 * d == (compactAdd n k).size && a.randCount + d == (compactAdd n k).randCount

#guard [2, 3, 4, 8, 32, 64].all fun k =>
  saves (refreshThree k) (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
    (refreshThree_buildOk k)) 1 &&
  saves (ringRefresh 4 k) (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
    (ringRefresh_four_buildOk k)) 2 &&
  saves (ringRefresh 5 k) (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
    (ringRefresh_five_buildOk k)) 5

end Masking.PINIJoined
