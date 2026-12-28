/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Robust.Util

/-!
# Checks of the fast checker

This file compares the fast checker of `MaskingTest.Robust.Util` with the decision procedures of
the library on very small circuits. The library notions are the reference.

The first version of the checker gave a wrong result for the first three circuits. The independent
review found these errors. Each of these circuits shows one condition that is easy to omit:

* `idCircuit`: the probe on the constant wire `none` can observe other wires.
* `zeroShares`: a circuit with zero shares needs the empty simulation set.
* `twoOutputs`: SNI examines each output share separately, but PINI examines all output shares
  with one index together.

The circuit `swapped` shows that the condition on the output wires in
`Masking.RegisterCircuit.isRobustPINI_of_wireSupport` cannot be omitted.
-/

namespace MaskingTest.Robust

open Masking Cslib.Circuits

/-- The checker agrees with the decision procedures of the library for the order one. The four
values are probing security, NI, SNI, and PINI. -/
def agrees {m n o : Nat} (c : MaskedCircuit boolSignature (Fin m) (Fin o) n n)
    (ext : Option (Wire c.inputCount c.size) → Finset (Option (Wire c.inputCount c.size)))
    (expected : Bool × Bool × Bool × Bool) : Bool :=
  let G := c.toGadget boolInterp
  (tableOf c boolInterp ext).notions == expected &&
    (decide (IsRobustProbingSecure G ext (boolEncoding n) 1), decide (IsRobustNI G ext 1),
      decide (IsRobustSNI G ext 1), decide (IsRobustPINI G ext 1)) == expected

/-! ### The probe on the wire `none` -/

/-- The circuit with one sharing, two shares, and no gates. -/
def idCircuit : MaskedCircuit boolSignature (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 (pure [[shareId 2 0 0, shareId 2 0 1]])

/-- An extension map with a large probe on the wire `none`. -/
def extOfNone : Option (Wire idCircuit.inputCount idCircuit.size) →
    Finset (Option (Wire idCircuit.inputCount idCircuit.size))
  | none => Finset.univ
  | some w => {some w}

#guard decide ((idCircuit.toGadget boolInterp).IsExtension extOfNone)
#guard agrees idCircuit extOfNone (false, false, false, false)
#guard agrees idCircuit (fun w => {w}) (true, true, false, true)

/-! ### Zero shares -/

/-- The circuit with zero shares, one random bit, and no gates. -/
def zeroShares : MaskedCircuit boolSignature (Fin 1) (Fin 1) 0 0 :=
  MaskedCircuit.build 1 0 0 1 1 (do
    let _ ← freshRand (randId 1 0 0)
    pure [[]])

#guard agrees zeroShares zeroShares.combinational.glitchExt (true, true, true, true)

/-! ### Two output sharings -/

/-- The program with `u = x₀ ⊕ r` and `v = x₁ ⊕ r`. The output sharings are `[u, v]` and
`[v, u]`. -/
def twoOutputsBody : BuildM boolSignature (1 * 2 + 1) (List (List WireId)) := do
  let r ← freshRand (randId 1 2 0)
  let u ← Bit.xor (shareId 2 0 0) r
  let v ← Bit.xor (shareId 2 0 1) r
  pure [[u, v], [v, u]]

/-- The circuit with two output sharings. The two output shares with the index `0` give
`x₀ ⊕ x₁`. -/
def twoOutputs : MaskedCircuit boolSignature (Fin 1) (Fin 2) 2 2 :=
  MaskedCircuit.build 1 2 2 2 1 twoOutputsBody

#guard MaskedCircuit.buildOk 1 2 2 2 1 twoOutputsBody
#guard agrees twoOutputs (fun w => {w}) (true, true, true, false)
#guard agrees twoOutputs twoOutputs.combinational.glitchExt (true, true, false, false)

/-! ### Outputs in the reverse order -/

/-- The circuit with one sharing, no gates, and the output shares in the reverse order. Each wire
depends on one share index only, but the output share `0` is the input share `1`. -/
def swapped : MaskedCircuit boolSignature (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 (pure [[shareId 2 0 1, shareId 2 0 0]])

#guard agrees swapped swapped.combinational.glitchExt (true, true, false, false)

end MaskingTest.Robust
