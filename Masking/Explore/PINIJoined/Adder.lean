/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Table
public import Masking.Gadgets.CGV14.Ripple

/-!
# A two-input addition with a single refresh

Extend a one-input refresh circuit with a second input that passes through
unchanged. Apply the addition to the two outputs of this extended circuit.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits PINIConv

variable {n k t : ℕ}

/-- Apply a unary circuit to the first sharing and keep the second sharing. -/
def onFirst (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    MaskedCircuit (wordSignature k) (Fin 2) (Fin 2) n n where
  inputCount := c.inputCount + n
  randCount := c.randCount
  size := c.size
  program := liftProgram n c.program
  src := Fin.addCases (fun a => (c.src a).map (fun p => (0,p.2)) id)
    (fun j => .inl (1,j))
  out i j := if i = 0 then (c.out 0 j).map (liftWire n) else some (.input (Fin.natAdd c.inputCount j))

/-- Valid output positions remain valid after adding the second sharing. -/
theorem onFirst_wellFormed {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n}
    (h : c.WellFormed) : (onFirst c).WellFormed := by
  intro i j
  fin_cases i
  · simpa [onFirst] using h 0 j
  · rfl

/-- One full refresh of the first operand followed by the original secure addition. -/
def refreshedAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  seqCircuit (secAdd n k) (onFirst (fullRefresh n k))
    (onFirst_wellFormed (fullRefresh_wellFormed n k))

/-- Use a share-wise operation when the word or sharing has at most one component. -/
def piniAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  if k ≤ 1 then xorGadget n k else if n ≤ 1 then addGadget n k else refreshedAdd n k

end Masking.PINIJoined
