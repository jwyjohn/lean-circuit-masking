/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.OneWord

/-!
# Exhaustive checks for the one-word SNI conversion
-/

namespace MaskingTest

open Masking

private def checkOneWord (k : ℕ) : Bool :=
  let c := oneWordB2A k
  let G := c.toGadget (wordInterp k)
  MaskedCircuit.buildOk 1 2 2 1 1 (oneWordB2ABody k) &&
    c.randCount == 1 && c.size == 7 && c.depth (fun _ => 1) == 4 &&
    decide (∀ x (r : Fin 1 → BitVec k), G.output x r 0 = ![(x 0 0 ^^^ x 0 1) - r 0, r 0]) &&
    decide (Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) id) &&
    decide (IsSNI G 1)

#guard checkOneWord 0
#guard checkOneWord 1
#guard checkOneWord 2

-- Flip the high bit of the first input share and keep the other inputs fixed.
private def affected : Finset (Fin 2 × Fin 2) :=
  let bit (a b r : BitVec 2) (p : Fin 2 × Fin 2) :=
    let G := (oneWordB2A 2).toGadget (wordInterp 2)
    (G.output (fun _ => ![a,b]) (fun _ => r) 0 p.1).getLsbD p.2
  Finset.univ.filter fun p => ∃ a b r, bit a b r p ≠ bit (a ^^^ 2) b r p

#guard !decide (2 ≤ affected.card)
#guard affected == {(0,1)}

-- Each of the two words has three preimages in this coin space.
private def sixCoins :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec 1) (BitVec 1 × Fin 3)
      (Option (Cslib.Circuits.Wire 3 7)) where
  wire w x r := ((oneWordB2A 1).toGadget (wordInterp 1)).wire w x (fun _ => r.1)
  out := (oneWordB2A 1).out

#guard decide (Implements sixCoins (xorEncoding 2 1) (addEncoding 2 (BitVec 1)) id)
#guard decide (IsSNI sixCoins 1)

end MaskingTest
