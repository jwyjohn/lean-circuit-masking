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

-- The two operations do not commute at width two.
#guard decide (∀ x r, (chain 2 [(1, 0), (0, 1)]).output x r 0 =
  ![(((x 0 0 ^^^ x 0 1) + 1) ^^^ 1) ^^^ x 0 1, x 0 1])

private def checkCircuit (k : ℕ) (ps : List (BitVec k × BitVec k)) (gates coins : ℕ) : Bool :=
  let c := circuit ps
  c.size == gates && c.randCount == coins &&
    decide (∀ x (r : Fin 1 → BitVec k),
      (c.toGadget (wordInterp k)).output x (fun _ => r 0) = (chain k ps).output x r)

#guard checkCircuit 2 [] 0 0
#guard checkCircuit 0 [(0, 0)] 21 1
#guard checkCircuit 1 [(1, 1)] 21 1
#guard checkCircuit 2 [(1, 0), (0, 1)] 52 1
#guard checkSharedWires ((circuit [(1, 1)]).toGadget (wordInterp 1))

end MaskingTest
