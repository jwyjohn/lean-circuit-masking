/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the limits of the randomness lower bound

The `#guard` checks are evaluations by the compiler. They are not proofs.
They show that the hypotheses of the lower bounds are necessary:

* the bounds for the number of random words need words with `k ≥ 1` bits;
* the general statements need an input encoding that has a sharing of each secret;
* the converse needs the hypothesis on the output encoding;
* `HasUniformOutput` holds for an empty reason if the secret has no sharing.

The review of this direction gave these examples.

Use `lake build MaskingTest.LowerBounds.Refresh.Boundary`.
-/

namespace MaskingTest.LowerBounds.Refresh

open Masking Cslib.Circuits

/-! ### Words with zero bits -/

/-- The circuit that gives its input shares as output shares. It has no gate and no random word. -/
def copyThree (k : Nat) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 0 (pure [shareIds 3 0])

#guard MaskedCircuit.buildOk (σ := wordSignature 0) 1 3 3 1 0 (pure [shareIds 3 0])
#guard (copyThree 0).randCount == 0
#guard decide (Implements (gadget 0 (copyThree 0)) (xorEncoding 3 0) (xorEncoding 3 0) (fun s => s))
#guard decide (IsSNI (gadget 0 (copyThree 0)) 2)
#guard !decide (IsSNI (gadget 1 (copyThree 1)) 1)
#guard decide (IsSNI (gadget 0 (oneRandRefresh 0)) 2)
#guard decide (IsSNI (gadget 0 (refreshMasks 3 0)) 2)

/-! ### An input encoding with one secret only -/

/-- The encoding that gives the secret 0 for each pair of shares. -/
def zeroEncoding : Encoding 2 (BitVec 1) := ⟨fun _ => 0⟩

/-- The circuit with the constant output shares 0. It has no random word. -/
def zeroTwo : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 do
    let z ← Word.const 0
    pure [[z, z]]

#guard zeroTwo.randCount == 0
#guard decide (Implements (gadget 1 zeroTwo) zeroEncoding (xorEncoding 2 1) (fun s => s))
#guard decide (IsSNI (gadget 1 zeroTwo) 1)
#guard !decide (HasUniformOutput (gadget 1 zeroTwo) 0 0 (xorEncoding 2 1) 0)

/-! ### An output encoding that uses the first share only -/

/-- The encoding whose secret is the first share. -/
def firstEncoding : Encoding 2 (BitVec 1) := ⟨fun x => x 0⟩

/-- The circuit with the output shares `x₀` and `r`. -/
def firstTwo : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 do
    let r ← freshRand (randId 1 2 0)
    pure [[shareId 2 0 0, r]]

#guard !decide firstEncoding.IsShareBijective
#guard decide (∀ x, HasUniformOutput (gadget 1 firstTwo) x 0 firstEncoding (x 0 0))
#guard !decide (OutputsSimulatable (gadget 1 firstTwo) 1)

/-! ### A secret with no sharing -/

-- `zeroEncoding` has no sharing of the secret 1. Thus the statement holds for an empty reason.
#guard decide (HasUniformOutput (gadget 1 (fullRefresh 2 1)) 0 0 zeroEncoding 1)

end MaskingTest.LowerBounds.Refresh
