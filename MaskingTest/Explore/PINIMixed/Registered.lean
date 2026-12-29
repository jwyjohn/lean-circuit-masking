/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisteredArx
import Masking.Explore.PINIMixed.RegisteredSmall

/-!
# Registered word conversions

Evaluate the masked recombination identities and the actual circuits on small words.
-/

namespace MaskingTest.PINIMixed.Registered

open Masking Masking.PINIMixed

#guard decide (∀ x y s d : BitVec 3,
  ((((x ^^^ s ^^^ y) - y) ^^^ d) ^^^ (((x - s) ^^^ (x ^^^ s)) ^^^ d)) + (y ^^^ s)
    = x ^^^ y)

#guard decide (∀ x y z s p q r : BitVec 2,
  let a := ((x &&& (y ^^^ s)) <<< 1) ^^^ p
  let b := ((x &&& z) <<< 1) ^^^ q
  let c := ((y &&& z) <<< 1) ^^^ r
  let d := ((y &&& s) <<< 1) ^^^ p ^^^ q ^^^ r ^^^ s
  a ^^^ d ^^^ b ^^^ c = ((((z ^^^ s) &&& (x ^^^ y)) ^^^ (x &&& y)) <<< 1) ^^^ s)

private def cost {k : ℕ} (c : RegConversion k) : ℕ × ℕ × ℕ × ℕ :=
  (c.size, c.regCount, latency c, c.randCount)

#guard cost (robustB2A 3) == (12, 3, 2, 2)
#guard cost (robustA2B 0) == (0, 0, 0, 0)
#guard cost (robustA2B 1) == (0, 0, 0, 0)
#guard cost (robustA2B 2) == (26, 6, 3, 4)
#guard cost (robustA2B 8) == (92, 24, 15, 4)

#guard decide (Implements ((robustB2A 3).toGadget (regInterp (wordInterp 3)))
  (xorEncoding 2 3) (addEncoding 2 (BitVec 3)) fun s => s)
#guard decide (Implements ((robustA2B 2).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) fun s => s)

#guard registeredAdderCost 1 == (26, 6, 4)
#guard registeredAdderCost 8 == (118, 30, 8)

private def sharedKey (_ : ℕ) : Fin 1 := 0

#guard
  let s := registeredArx 2 1 1 sharedKey 2
  (s.net.gates, (registeredArxNet 2 1 1 sharedKey 2).regs, s.net.rands) == (136, 24, 16)

example : IsRobustPINI (registeredAdder 8) (registeredAdderExt 8) 1 :=
  registeredAdder_isRobustPINI 8 1

example : IsRobustProbingSecure (registeredArx 8 3 2 sharedKey 2).gadget
    (registeredArxNet 8 3 2 sharedKey 2).ext (xorEncoding 2 8) 1 :=
  registeredArx_isRobustProbingSecure 8 3 2 sharedKey 2

end MaskingTest.PINIMixed.Registered
