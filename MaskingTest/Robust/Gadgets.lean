/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Robust.And3Flat
import Masking.Robust.HPC2
import Masking.Robust.Linear
import Masking.Robust.Transition
import MaskingTest.Robust.Util

/-!
# Evaluations for the glitch-robust probing model

Each check of this file is a compiled evaluation. It is not a proof. The checks for the order one
use the fast checker of `MaskingTest.Robust.Util`. The checker has no proof. Its results agree with
the theorems of `Masking.Robust.Mult`, `Masking.Robust.HPC2`, and `Masking.Robust.And3Flat`.
-/

namespace MaskingTest.Robust

open Masking Cslib.Circuits

/-! ### The builds -/

#guard MaskedCircuit.buildOk 2 2 2 1 1 domAndRegBody
#guard MaskedCircuit.buildOk 2 2 2 1 1 domAndRegOutBody
#guard MaskedCircuit.buildOk 2 2 2 1 1 hpc2Body
#guard (domAndReg.size, domAndReg.regCount) == (10, 2)
#guard (domAndRegOut.size, domAndRegOut.regCount) == (12, 4)
#guard (hpc2.size, hpc2.regCount) == (26, 12)

/-! ### The notions for the order one: probing security, NI, SNI, PINI -/

/-- The interpretation of the bit-level basis with registers. -/
abbrev bitReg := regInterp boolInterp

-- The DOM AND without registers, with glitches and in the standard model.
#guard (tableOf domAnd boolInterp domAnd.combinational.glitchExt).notions ==
  (false, false, false, false)
#guard (tableOf domAnd boolInterp fun w => {w}).notions == (true, true, true, false)
-- The DOM AND with registers on the resharing terms.
#guard (tableOf domAndReg.toMaskedCircuit bitReg domAndReg.glitchExt).notions ==
  (true, true, false, false)
-- The DOM AND with registers on the resharing terms and on the output shares.
#guard (tableOf domAndRegOut.toMaskedCircuit bitReg domAndRegOut.glitchExt).notions ==
  (true, true, true, false)
-- The gadget HPC2, with glitches and in the standard model.
#guard (tableOf hpc2.toMaskedCircuit bitReg hpc2.glitchExt).notions == (true, true, false, true)
#guard (tableOf hpc2.toMaskedCircuit bitReg fun w => {w}).notions == (true, true, true, true)

/-! ### The gadget HPC2 with three shares

The fast checker examines the order one only. The theorem `Masking.hpc2Shares_isRobustPINI` is for
each order. -/

#guard MaskedCircuit.buildOk 2 3 3 1 3 (HPC2.body 3)
#guard ((hpc2Shares 3).size, (hpc2Shares 3).regCount, (hpc2Shares 3).randCount) == (66, 30, 3)
#guard (tableOf (hpc2Shares 3).toMaskedCircuit bitReg (hpc2Shares 3).glitchExt).pini

/-! ### The extended probes

The identifiers `0` to `4` are `a₀`, `a₁`, `b₀`, `b₁`, and the random bit. The identifier of gate
`j` is `5 + j`. -/

#guard ((tableOf domAnd boolInterp domAnd.combinational.glitchExt).extIds.drop 11) ==
  [[0, 2, 3, 4], [1, 2, 3, 4]]
#guard ((tableOf domAndReg.toMaskedCircuit bitReg domAndReg.glitchExt).extIds.drop 13) ==
  [[0, 2, 11], [1, 3, 12]]

/-! ### The composition of two HPC2 gadgets

The circuit `Masking.hpc2And3Flat` is one flat circuit for the gadget `Masking.hpc2And3`. The map
`Masking.HPC2And3.toFlat` sends the wires of the composition to the wires of the flat circuit. The
theorem `Masking.hpc2And3Flat_wireMap` says that this map keeps the values and the extended probes.
The checks here give the numbers of the wires, and they examine the flat circuit without the
theorem. -/

#guard (hpc2And3Flat.size, hpc2And3Flat.regCount) == (52, 24)
-- The composition has 66 wires, and the flat circuit has 61 wires. Both numbers include the wires
-- `none`. The map reaches each wire of the flat circuit.
#guard Fintype.card ((Option (Wire hpc2.inputCount hpc2.size) ⊕ Unit × Fin 2) ⊕
  Option (Wire hpc2.inputCount hpc2.size)) == 66
#guard (Finset.univ.image HPC2And3.toFlat).card == 61
-- For each wire of the composition, the image of its extended probe is the glitch-extended probe on
-- the image of the wire.
#guard decide (∀ w, (hpc2And3Ext w).image HPC2And3.toFlat =
  hpc2And3Flat.glitchExt (HPC2And3.toFlat w))
#guard (tableOf hpc2And3Flat.toMaskedCircuit bitReg hpc2And3Flat.glitchExt).pini

/-! ### Share-wise gadgets -/

-- The extended probe on an output share of the XOR gadget observes two input shares with the same
-- index.
#guard (xorGadget 2 1).combinational.glitchExt ((xorGadget 2 1).out 0 1) =
  {some (.input ⟨1, by decide⟩), some (.input ⟨3, by decide⟩)}

/-! ### The decision procedures and the transitions on a very small gadget -/

/-- The gadget with one sharing and no gates. -/
abbrev wires : Gadget Unit Unit 2 2 Bool Unit (Unit × Fin 2) := Gadget.wiring Unit 2 Bool

/-- The assignment of the wires to the cycles. The two shares use one circuit wire: first share
`0`, then share `1`. This assignment is an input of the check, not a result. -/
def prevShare : Unit × Fin 2 → Option (Unit × Fin 2)
  | (_, 1) => some ((), 0)
  | _ => none

#guard decide (IsRobustPINI wires (fun w => {w}) 1)
#guard !decide (IsRobustPINI wires (fun _ => Finset.univ) 1)
-- The gadget is 1-probing secure in the standard model, but not with transitions.
#guard decide (IsRobustProbingSecure wires (fun w => {w}) (boolEncoding 2) 1)
#guard !decide (IsRobustProbingSecure wires (transitionExt prevShare) (boolEncoding 2) 1)
-- The reason: the probe on share `1` observes the two shares, and their XOR is the secret.
#guard transitionExt prevShare ((), 1) = {((), 0), ((), 1)}
#guard decide (∀ x : Unit → Fin 2 → Bool, (boolEncoding 2).decode (x ()) = (x () 0 ^^ x () 1))
-- The projection to transitions needs a map that is an extension. With the empty map, the combined
-- probes observe nothing. Then PINI for the combined map does not give PINI for transitions.
#guard decide (IsRobustPINI wires (transitionGlitchExt prevShare fun _ => ∅) 1)
#guard !decide (wires.IsExtension (transitionGlitchExt prevShare fun _ => ∅))
#guard !decide (IsRobustPINI wires (transitionExt prevShare) 1)

end MaskingTest.Robust
