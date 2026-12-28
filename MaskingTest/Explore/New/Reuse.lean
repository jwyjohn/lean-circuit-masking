/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.Reuse

/-!
# Exhaustive single-wire checks with common coins

Compare each wire at each secret to the same wire at secret zero.
This avoids enumerating all subsets of the combined wire type.
-/

namespace MaskingTest

open Masking

/-- Check every single-wire histogram against the zero secret. -/
def checkSharedWires {k : ℕ} {W : Type} [Fintype W]
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → BitVec k) W) : Bool :=
  let sample (w : W) (s : BitVec k) (p : BitVec k × BitVec k) :=
    G.wire w (fun _ => ![s ^^^ p.1, p.1]) (fun _ => p.2)
  decide (∀ w s, SameDist (sample w s) (sample w 0))

private def checkRoundTrip (k : ℕ) : Bool :=
  let G := Gadget.compShared (R := Fin 1 → BitVec k) ((goubinA2B k).toGadget (wordInterp k))
    ((goubinB2A k).toGadget (wordInterp k))
  checkSharedWires G && decide (∀ x r, G.output x r = x)

#guard checkRoundTrip 1
#guard checkRoundTrip 2

end MaskingTest
