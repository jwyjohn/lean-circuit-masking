/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.Network
public import Masking.Circuit.Masked

/-!
# Cells from masked circuits

A masked circuit with the same number of input shares and output shares gives a cell of a
network.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The cell of a masked circuit for an interpretation of the gates. -/
abbrev MaskedCircuit.toCell {σ : Signature.{0}} {V : Type} {a b n : ℕ} [Inhabited V] [Fintype V]
    (c : MaskedCircuit σ (Fin a) (Fin b) n n) (I : Interpretation σ V) : Cell V n :=
  ⟨Fin a, Fin b, Fin c.randCount → V, Option (Wire c.inputCount c.size), c.toGadget I⟩

/-- The cell of a word-level circuit. -/
abbrev wordCell {k n a b : ℕ} (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n) :
    Cell (BitVec k) n :=
  c.toCell (wordInterp k)

end Masking
