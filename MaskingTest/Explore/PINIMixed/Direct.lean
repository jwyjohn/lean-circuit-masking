/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.DirectRounds

/-!
# Direct addition rounds on two shares

The checks use two different keys and include the empty network.
-/

namespace MaskingTest.PINIMixed

open Masking Masking.PINIMixed Masking.PINIJoined

private def schedule (j : ℕ) : Fin 2 := ⟨j % 2, Nat.mod_lt _ (by decide)⟩

#guard [carryAdd 2 2, piniAdd 2 2].all fun c =>
  (List.range 4).all fun m =>
    let S := directRounds c 1 2 schedule m
    let x : Fin 2 ⊕ Fin 2 → BitVec 2 := Sum.elim ![1, 3] ![2, 0]
    decide (S.net.WellTyped (fun _ => .bool)) && S.net.gates == m * (c.size + 16) &&
      S.net.rands == m * c.randCount && S.net.cells.length == 5 * m &&
      (S.net.eval x S.px, S.net.eval x S.py) == arxState 1 2 schedule x m

#guard decide (Implements (directRounds (carryAdd 2 1) 1 1 (fun _ => (0 : Fin 1)) 1).gadget
  (xorEncoding 2 1) (xorEncoding 2 1)
  fun s i => if i = 0 then s (.inl 0) + s (.inl 1) ^^^ s (.inr 0)
    else s (.inl 1) ^^^ (s (.inl 0) + s (.inl 1) ^^^ s (.inr 0)))

end MaskingTest.PINIMixed
