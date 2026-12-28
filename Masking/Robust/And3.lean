/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Composition
public import Masking.Robust.Mult

/-!
# A composition of two HPC2 gadgets

This file applies the composition theorem of `Masking.Robust.Composition` to a concrete circuit.
The gadget `Masking.hpc2And3` computes the AND of three secrets with two HPC2 gadgets. The first
gadget computes the AND of the first two secrets. Its output shares go into the second gadget.

The output shares of the HPC2 gadget are the outputs of combinational gates. Thus the glitches of
the first gadget go into the second gadget, and the extension map `Masking.hpc2And3Ext` includes
them. The file `Masking.Robust.And3Flat` transfers the statements to one flat circuit.

## Main statements

* `Masking.hpc2And3_implements`: the gadget computes the AND of the three secrets.
* `Masking.hpc2And3_isRobustPINI`: the gadget is glitch-robust PINI for each order.
* `Masking.hpc2And3_isRobustProbingSecure`: the gadget is glitch-robust 1-probing secure.
* `Masking.hpc2And3Ext_crosses`: an extended probe on a wire of the second gadget observes wires
  of the first gadget. Thus the instance uses the new part of the composition theorem.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The gadget of the HPC2 circuit. -/
abbrev hpc2Gadget : Gadget (Fin 2) (Fin 1) 2 2 Bool (Fin hpc2.randCount → Bool)
    (Option (Wire hpc2.inputCount hpc2.size)) :=
  hpc2.toGadget (regInterp boolInterp)

/-- The first layer: HPC2 on the first two inputs, and wires for the third input. -/
abbrev hpc2And3First : Gadget (Fin 2 ⊕ Unit) (Fin 1 ⊕ Unit) 2 2 Bool
    ((Fin hpc2.randCount → Bool) × Unit)
    (Option (Wire hpc2.inputCount hpc2.size) ⊕ Unit × Fin 2) :=
  hpc2Gadget.par (Gadget.wiring Unit 2 Bool)

/-- The inputs of the second layer: the output of the first HPC2 gadget and the third input. -/
def hpc2And3Sel (i : Fin 2) : Fin 1 ⊕ Unit := if i = 0 then .inl 0 else .inr ()

/-- The AND of three secrets with two HPC2 gadgets. -/
abbrev hpc2And3 := (hpc2Gadget.mapInputs hpc2And3Sel).comp hpc2And3First

/-- The extension map of the first layer. -/
abbrev hpc2And3FirstExt := parExt hpc2.glitchExt fun w : Unit × Fin 2 => {w}

/-- The input map of the second layer. -/
abbrev hpc2And3Src (w : Option (Wire hpc2.inputCount hpc2.size)) :
    Option ((Fin 1 ⊕ Unit) × Fin 2) :=
  (hpc2.inputSrc w).map (Prod.map hpc2And3Sel id)

/-- The glitch-extended probes of the composition. -/
abbrev hpc2And3Ext := compExt hpc2And3First hpc2And3FirstExt hpc2.glitchExt hpc2And3Src

/-- Correctness: the gadget computes the AND of the three secrets. -/
theorem hpc2And3_implements :
    Implements hpc2And3 (boolEncoding 2) (boolEncoding 2)
      (fun s _ => (s (.inl 0) && s (.inl 1)) && s (.inr ())) := by
  intro x r k
  have h₂ := hpc2_implements
    (fun i => hpc2And3First.output x r.1 (hpc2And3Sel i)) r.2 k
  have h₁ := hpc2_implements (fun i => x (.inl i)) r.1.1 0
  exact h₂.trans (congrArg (· && (boolEncoding 2).decode (x (.inr ()))) h₁)

/-- The gadget is glitch-robust PINI for each order. -/
theorem hpc2And3_isRobustPINI (t : ℕ) : IsRobustPINI hpc2And3 hpc2And3Ext t := by
  have hw : IsRobustPINI (Gadget.wiring Unit 2 Bool) (fun w => {w}) t :=
    isRobustPINI_singleton_iff.mpr (isPINI_wiring t)
  have hwe : (Gadget.wiring Unit 2 Bool).IsExtension (fun w => {w}) :=
    Gadget.isExtension_of_mem fun w => Finset.mem_singleton_self w
  exact ((hpc2_isRobustPINI t).mapInputs hpc2And3Sel).comp ((hpc2_isRobustPINI t).par hw)
    ((hpc2.isExtension_glitchExt _).par hwe)
    ((hpc2.isInputMap_inputSrc (regInterp boolInterp)).mapInputs hpc2And3Sel)

/-- The gadget is glitch-robust 1-probing secure. -/
theorem hpc2And3_isRobustProbingSecure :
    IsRobustProbingSecure hpc2And3 hpc2And3Ext (boolEncoding 2) 1 :=
  (hpc2And3_isRobustPINI 1).isRobustProbingSecure (boolEncoding_isPrivate 1)

/-- The extended probe on the gate `¬ a₀` of the second gadget observes the three registers in
front of the output share `0` of the first gadget. -/
theorem hpc2And3Ext_crosses :
    hpc2And3Ext (.inr (some (.gate (3 : Fin 26)))) =
      {.inl (.inl (some (.gate (2 : Fin 26)))), .inl (.inl (some (.gate (6 : Fin 26)))),
        .inl (.inl (some (.gate (10 : Fin 26))))} := by
  decide +kernel

end Masking
