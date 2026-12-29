/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.BitRegisters
import MaskingTest.Explore.PINIMixed.Robust

/-!
# One random word with separate registers for the bit positions

Check the formulas for isolated bit pairs at a fixed first share and
their XOR fold at widths zero through four. At width zero the fold is
empty. The actual circuit processes position zero even at that width.
Circuit counts cover widths zero through eight. The implementation
and extended probes of the circuit are checked at width three.
-/

namespace MaskingTest.PINIMixed.BitRegisters

open Masking Masking.PINIMixed

private def pair (i : ℕ) {k : ℕ} (x y r : BitVec k) : BitVec k × BitVec k :=
  let a := x ^^^ r
  let bit := BitVec.twoPow k i
  (((a ^^^ y) - y) &&& bit, ((x - r) ^^^ a) &&& bit)

private def checks (k : ℕ) : Bool :=
  let dist (i : ℕ) (x y : BitVec k) := Finset.univ.val.map (pair i x y)
  decide (∀ (i : Fin k) (x y : BitVec k), dist i.val x y = dist i.val x 0) &&
  decide (∀ x y r : BitVec k,
    let v := (List.range k).foldl (fun z i => z ^^^ (pair i x y r).1 ^^^ (pair i x y r).2) 0
    v + (y ^^^ r) = x ^^^ y)

#guard (List.range 5).all checks

#guard (List.range 9).all fun k =>
  let c := oneRandRobustB2A k
  (c.size, c.regCount, latency c, c.randCount) == (14 + 8 * (k - 1), 4 + 3 * (k - 1), 3, 1)

#guard decide (Implements ((oneRandRobustB2A 3).toGadget (regInterp (wordInterp 3)))
  (xorEncoding 2 3) (addEncoding 2 (BitVec 3)) fun s => s)
#guard Robust.robustOne (regInterp (wordInterp 3)) (oneRandRobustB2A 3)

example : IsRobustPINI ((oneRandRobustB2A 32).toGadget (regInterp (wordInterp 32)))
    (oneRandRobustB2A 32).glitchExt 1 := oneRandRobustB2A_isRobustPINI 32 1

end MaskingTest.PINIMixed.BitRegisters
