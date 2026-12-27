/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.Rounds
import MaskingTest.Explore.New.Reuse

/-!
# Evaluate full rounds on all input tuples and all common coins
-/

namespace MaskingTest
open Masking Masking.GoubinRounds

@[instance_reducible] private def wireFintype (k : ℕ) : (n : ℕ) → Fintype (Wires k n)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | n + 1 =>
    letI := wireFintype k n
    inferInstanceAs (Fintype (RoundWire k ⊕ Wires k n))

private def checkChain (k : ℕ) (ps : List (BitVec k × BitVec k)) : Bool :=
  letI := wireFintype k ps.length
  let G := chain k ps
  checkSharedWires G &&
    decide (∀ x r, G.output x r 0 =
      ![GoubinRounds.eval ps (x 0 0 ^^^ x 0 1) ^^^ x 0 1, x 0 1])

#guard checkChain 2 []
#guard checkChain 2 [(1, 2)]
#guard checkChain 1 [(1, 0), (1, 1)]

end MaskingTest
