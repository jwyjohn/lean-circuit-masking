/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.And3
public import Masking.Robust.WireMap

/-!
# The AND of three secrets as one flat circuit

The gadget `Masking.hpc2And3` is a composition of two HPC2 gadgets. This file defines one circuit
with 52 gates for the same function. In this circuit, the output wires of the first HPC2 gadget are
the input wires of the second HPC2 gadget. The theorems of `Masking.Robust.WireMap` transfer the
statements on the composition to the glitch-extended probes `Masking.RegisterCircuit.glitchExt` of
the flat circuit.

## Main statements

* `Masking.hpc2And3Flat_wireMap`: the map from the wires of the composition to the wires of the
  flat circuit keeps the values and the glitch-extended probes.
* `Masking.hpc2And3Flat_implements`: the flat circuit computes the AND of the three secrets.
* `Masking.hpc2And3Flat_isRobustPINI`: the flat circuit is glitch-robust PINI for each order.
* `Masking.hpc2And3Flat_isRobustProbingSecure`: the flat circuit is glitch-robust 1-probing secure.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The AND of three secrets with two HPC2 gadgets, as one program. The function `freshRand` counts
the random values. Thus the two calls have the same base. -/
def hpc2And3Body : BuildM (regSignature boolSignature) (3 * 2 + 2) (List (List WireId)) := do
  let r ← freshRand (randId 3 2 0)
  let r' ← freshRand (randId 3 2 0)
  let d₀ ← hpc2ShareM (shareId 2 0 0) (shareId 2 1 0) (shareId 2 1 1) r
  let d₁ ← hpc2ShareM (shareId 2 0 1) (shareId 2 1 1) (shareId 2 1 0) r
  let c₀ ← hpc2ShareM d₀ (shareId 2 2 0) (shareId 2 2 1) r'
  let c₁ ← hpc2ShareM d₁ (shareId 2 2 1) (shareId 2 2 0) r'
  pure [[c₀, c₁]]

/-- The flat circuit. -/
def hpc2And3Flat : RegisterCircuit (regSignature boolSignature) (Fin 3) (Fin 1) 2 2 :=
  (MaskedCircuit.build 3 2 2 1 2 hpc2And3Body).withRegs

/-- The build check of the program is true. -/
theorem hpc2And3Flat_buildOk : MaskedCircuit.buildOk 3 2 2 1 2 hpc2And3Body = true := by
  decide +kernel

/-- The number of gates. -/
theorem hpc2And3Flat_size : hpc2And3Flat.size = 52 := by
  decide +kernel

/-- The number of registers. -/
theorem hpc2And3Flat_regCount : hpc2And3Flat.regCount = 24 := by
  decide +kernel

namespace HPC2And3

/-- A circuit input of the flat circuit. The inputs `0` to `5` are the shares, and the inputs `6`
and `7` are the random bits. -/
abbrev input (a : Fin 8) : Wire hpc2And3Flat.inputCount hpc2And3Flat.size := .input a

/-- The gates of the two HPC2 gadgets have valid numbers in the flat circuit. -/
theorem gate_lt {j k : ℕ} (hk : k ≤ 26) (h : j < hpc2.size) : k + j < hpc2And3Flat.size := by
  rw [hpc2_size] at h
  rw [hpc2And3Flat_size]
  omega

/-- Gate `j` of the first HPC2 gadget is gate `j` of the flat circuit. -/
def gate₁ (j : Fin hpc2.size) : Fin hpc2And3Flat.size :=
  ⟨0 + j.val, gate_lt (Nat.zero_le _) j.isLt⟩

/-- Gate `j` of the second HPC2 gadget is gate `26 + j` of the flat circuit. -/
def gate₂ (j : Fin hpc2.size) : Fin hpc2And3Flat.size :=
  ⟨26 + j.val, gate_lt le_rfl j.isLt⟩

/-- The wires of the inputs of the first HPC2 gadget: the shares of the first two secrets and the
first random bit. -/
def inp₁ : Fin hpc2.inputCount → Wire hpc2And3Flat.inputCount hpc2And3Flat.size :=
  ![input 0, input 1, input 2, input 3, input 6]

/-- The wires of the inputs of the second HPC2 gadget: the output shares of the first gadget, the
shares of the third secret, and the second random bit. -/
def inp₂ : Fin hpc2.inputCount → Wire hpc2And3Flat.inputCount hpc2And3Flat.size :=
  ![.gate (gate₁ ⟨12, by rw [hpc2_size]; omega⟩), .gate (gate₁ ⟨25, by rw [hpc2_size]; omega⟩),
    input 4, input 5, input 7]

/-- The first HPC2 gadget is a part of the flat circuit. -/
theorem subCircuit₁ : SubCircuit hpc2 hpc2And3Flat inp₁ gate₁ fun _ => (0 : Fin 2) where
  embeds := .of_check (by decide +kernel) (by decide +kernel)
  rand := by decide +kernel

/-- The second HPC2 gadget is a part of the flat circuit. -/
theorem subCircuit₂ : SubCircuit hpc2 hpc2And3Flat inp₂ gate₂ fun _ => (1 : Fin 2) where
  embeds := .of_check (by decide +kernel) (by decide +kernel)
  rand := by decide +kernel

/-- The map from the wires of the composition to the wires of the flat circuit. It sends an output
wire of the first layer and the related input wire of the second layer to the same wire. -/
def toFlat : (Option (Wire hpc2.inputCount hpc2.size) ⊕ Unit × Fin 2) ⊕
    Option (Wire hpc2.inputCount hpc2.size) →
      Option (Wire hpc2And3Flat.inputCount hpc2And3Flat.size) :=
  Sum.elim (Sum.elim (Option.map (embed inp₁ gate₁)) fun w => some (input (![4, 5] w.2)))
    (Option.map (embed inp₂ gate₂))

/-- The secret of the flat circuit for each secret of the composition. -/
def secret : Fin 2 ⊕ Unit → Fin 3 := Sum.elim (![0, 1]) fun _ => 2

/-- The random values of the composition for the random values of the flat circuit. -/
def rands (r : Fin hpc2And3Flat.randCount → Bool) :
    ((Fin hpc2.randCount → Bool) × Unit) × (Fin hpc2.randCount → Bool) :=
  ((fun _ => r (0 : Fin 2), ()), fun _ => r (1 : Fin 2))

end HPC2And3

open HPC2And3

/-- The map `toFlat` keeps the values and the glitch-extended probes. -/
theorem hpc2And3Flat_wireMap :
    WireMap hpc2And3 hpc2And3Ext (hpc2And3Flat.toGadget (regInterp boolInterp))
      hpc2And3Flat.glitchExt toFlat secret rands :=
  ((WireMap.circuit subCircuit₁ (f := ![0, 1]) (by decide +kernel)).par
    (WireMap.wiring (a := fun w : Unit × Fin 2 => (![4, 5] w.2 : Fin 8)) (f := fun _ => (2 : Fin 3))
      (by decide +kernel))).comp subCircuit₂ hpc2And3Sel (by decide +kernel)

private theorem toFlat_surjective : Function.Surjective toFlat := by
  decide +kernel

private theorem rands_bijective : Function.Bijective rands := by
  decide +kernel

private theorem toFlat_out (k : Fin 1) (j : Fin 2) :
    hpc2And3Flat.out k j = toFlat (hpc2And3.out k j) := by
  revert k j
  decide +kernel

/-- Correctness: the flat circuit computes the AND of the three secrets. -/
theorem hpc2And3Flat_implements :
    Implements (hpc2And3Flat.toGadget (regInterp boolInterp)) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => (s 0 && s 1) && s 2) :=
  hpc2And3Flat_wireMap.implements toFlat_out hpc2And3_implements

/-- The flat circuit is glitch-robust PINI for each order. -/
theorem hpc2And3Flat_isRobustPINI (t : ℕ) :
    IsRobustPINI (hpc2And3Flat.toGadget (regInterp boolInterp)) hpc2And3Flat.glitchExt t :=
  hpc2And3Flat_wireMap.isRobustPINI rands_bijective toFlat_surjective toFlat_out
    (hpc2And3_isRobustPINI t)

/-- The flat circuit is glitch-robust 1-probing secure. -/
theorem hpc2And3Flat_isRobustProbingSecure :
    IsRobustProbingSecure (hpc2And3Flat.toGadget (regInterp boolInterp)) hpc2And3Flat.glitchExt
      (boolEncoding 2) 1 :=
  (hpc2And3Flat_isRobustPINI 1).isRobustProbingSecure (boolEncoding_isPrivate 1)

end Masking
