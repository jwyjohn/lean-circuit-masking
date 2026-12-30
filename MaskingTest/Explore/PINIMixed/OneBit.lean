/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.BooleanTree
import MaskingTest.Robust.Util

/-! Evaluate all single probes from one table of wire values. -/
namespace MaskingTest.PINIMixed
open Masking Masking.PINIMixed Cslib.Circuits

private def oneBitInterp : Interpretation (regSignature (wordSignature 1)) Bool :=
  fun op x => (regInterp (wordInterp 1) op (fun i => BitVec.ofBool (x i))).getLsbD 0

#guard ∀ w : BitVec 1, BitVec.ofBool (w.getLsbD 0) = w
#guard ∀ b : Bool, (BitVec.ofBool b).getLsbD 0 = b

/-- Check every input, tape and glitch extension for two one-bit shares. -/
def oneBitPINI (c : RegisteredConversion 2 1) : Bool :=
  let t := MaskingTest.Robust.tableOf c.toMaskedCircuit oneBitInterp c.glitchExt
  t.vals.size == 4 && t.vals.all (fun v => v.size == 2^c.randCount) &&
    t.ext.size == c.inputCount+c.size && t.pini

end MaskingTest.PINIMixed
