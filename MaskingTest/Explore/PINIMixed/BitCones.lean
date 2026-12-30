/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A
import MaskingTest.Explore.PINIMixed.Robust
import MaskingTest.Robust.Util

/-! Evaluate the two registered trees with a table of all wire values at width one. -/

namespace MaskingTest.PINIMixed.BitCones
open Masking Masking.PINIMixed Cslib.Circuits

private def bit : Interpretation (regSignature (wordSignature 1)) Bool :=
  fun op x => (regInterp (wordInterp 1) op (fun i => BitVec.ofBool (x i))).getLsbD 0

#guard ∀ w : BitVec 1, BitVec.ofBool (w.getLsbD 0) = w
#guard ∀ b : Bool, (BitVec.ofBool b).getLsbD 0 = b

private def check (c : RegisteredConversion 2 1) :=
  let t := MaskingTest.Robust.tableOf c.toMaskedCircuit bit c.glitchExt
  t.vals.size == 4 && t.vals.all (fun v => v.size == 2^c.randCount) &&
    t.ext.size == c.inputCount + c.size && t.pini

#guard [robustKsA2B 2 1, robustRecA2B 2 1].all fun c =>
  check c && Robust.robustOne (regInterp (wordInterp 1)) c

#guard [robustKsB2A 2 1, robustRecB2A 2 1].all fun c =>
  check c && decide (Implements (c.toGadget (regInterp (wordInterp 1)))
    (xorEncoding 2 1) (addEncoding 2 (BitVec 1)) (fun s => s))

end MaskingTest.PINIMixed.BitCones
