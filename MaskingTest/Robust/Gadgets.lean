/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Robust.And3
import Masking.Robust.Linear
import Masking.Robust.Transition
import MaskingTest.Robust.Util

/-!
# Evaluations for the glitch-robust probing model

Each check of this file is a compiled evaluation. It is not a proof. The checks for the order one
use the fast checker of `MaskingTest.Robust.Util`. The checker has no proof. Its results agree with
the theorems of `Masking.Robust.Mult`.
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

/-! ### The extended probes

The identifiers `0` to `4` are `a₀`, `a₁`, `b₀`, `b₁`, and the random bit. The identifier of gate
`j` is `5 + j`. -/

#guard ((tableOf domAnd boolInterp domAnd.combinational.glitchExt).extIds.drop 11) ==
  [[0, 2, 3, 4], [1, 2, 3, 4]]
#guard ((tableOf domAndReg.toMaskedCircuit bitReg domAndReg.glitchExt).extIds.drop 13) ==
  [[0, 2, 11], [1, 3, 12]]

/-! ### The composition of two HPC2 gadgets

The program `and3Body` is one flat circuit for the gadget `Masking.hpc2And3`. The check compares
the glitch-extended probes of the flat circuit with the extension map of the composition
theorem. -/

/-- The AND of three secrets with two HPC2 gadgets, as one program. The function `freshRand` counts
the random values. Thus the two calls have the same base. -/
def and3Body : BuildM (regSignature boolSignature) (3 * 2 + 2) (List (List WireId)) := do
  let r ← freshRand (randId 3 2 0)
  let r' ← freshRand (randId 3 2 0)
  let d₀ ← hpc2ShareM (shareId 2 0 0) (shareId 2 1 0) (shareId 2 1 1) r
  let d₁ ← hpc2ShareM (shareId 2 0 1) (shareId 2 1 1) (shareId 2 1 0) r
  let c₀ ← hpc2ShareM d₀ (shareId 2 2 0) (shareId 2 2 1) r'
  let c₁ ← hpc2ShareM d₁ (shareId 2 2 1) (shareId 2 2 0) r'
  pure [[c₀, c₁]]

/-- The flat circuit. -/
def and3 : RegisterCircuit (regSignature boolSignature) (Fin 3) (Fin 1) 2 2 :=
  (MaskedCircuit.build 3 2 2 1 2 and3Body).withRegs

/-- The identifier in the flat circuit of a wire of the composition. The inputs of the flat
circuit are `0` to `7`, the gates of the first gadget are `8` to `33`, and the gates of the second
gadget are `34` to `59`. -/
def flatId : (Option (Wire hpc2.inputCount hpc2.size) ⊕ Unit × Fin 2) ⊕
    Option (Wire hpc2.inputCount hpc2.size) → Nat
  | .inl (.inl (some (.input a))) => [0, 1, 2, 3, 6].getD a.val 60
  | .inl (.inl (some (.gate j))) => 8 + j.val
  | .inl (.inr (_, j)) => 4 + j.val
  | .inr (some (.input a)) => [8 + 12, 8 + 25, 4, 5, 7].getD a.val 60
  | .inr (some (.gate j)) => 34 + j.val
  | _ => 60

/-- The flat wire for an identifier. -/
def flatWire (a : Nat) : Option (Wire and3.inputCount and3.size) := resolve _ _ a

/-- For each wire of the composition, its extended probe gives the extended probe of the related
wire of the flat circuit. -/
def compExtAgrees : Bool :=
  let ws : List (Option (Wire hpc2.inputCount hpc2.size)) := (List.range 31).map (resolve _ _)
  let all := ws.map (fun w => Sum.inl (Sum.inl w)) ++
    [.inl (.inr ((), 0)), .inl (.inr ((), 1))] ++ ws.map Sum.inr
  all.all fun w =>
    decide ((hpc2And3Ext w).image (fun v => flatWire (flatId v)) =
      and3.glitchExt (flatWire (flatId w)))

#guard MaskedCircuit.buildOk 3 2 2 1 2 and3Body
#guard (and3.size, and3.regCount) == (52, 24)
#guard compExtAgrees
#guard (tableOf and3.toMaskedCircuit bitReg and3.glitchExt).pini

/-! ### Share-wise gadgets -/

-- The extended probe on an output share of the XOR gadget observes two input shares with the same
-- index.
#guard (xorGadget 2 1).combinational.glitchExt ((xorGadget 2 1).out 0 1) =
  {some (.input ⟨1, by decide⟩), some (.input ⟨3, by decide⟩)}

/-! ### The decision procedures and the transitions on a very small gadget -/

/-- The gadget with one sharing and no gates. -/
abbrev wires : Gadget Unit Unit 2 2 Bool Unit (Unit × Fin 2) := Gadget.wiring Unit 2 Bool

/-- The two shares use one circuit wire: first share `0`, then share `1`. -/
def prevShare : Unit × Fin 2 → Option (Unit × Fin 2)
  | (_, 1) => some ((), 0)
  | _ => none

#guard decide (IsRobustPINI wires (fun w => {w}) 1)
#guard !decide (IsRobustPINI wires (fun _ => Finset.univ) 1)
#guard decide (IsRobustProbingSecure wires (fun w => {w}) (boolEncoding 2) 1)
-- A transition from share `0` to share `1` gives the secret with one probe.
#guard !decide (IsRobustProbingSecure wires (transitionExt prevShare) (boolEncoding 2) 1)

end MaskingTest.Robust
