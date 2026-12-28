/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Mult
public import Masking.Robust.Circuit

/-!
# First-order AND gadgets with registers

This file defines first-order AND gadgets on bits with explicit registers.
The file `Masking.Robust.Mult` gives their security in the glitch-robust probing model.

## Main definitions

* `Masking.domAndReg`: the DOM AND of `Masking.domAnd` with a register on each of the two
  resharing terms. The output shares are the outputs of combinational gates.
* `Masking.domAndRegOut`: the same gadget with one more register on each output share.
* `Masking.hpc2`: the gadget HPC2 with two shares.

## The DOM AND with registers

The circuits `domAndReg` and `domAndRegOut` are the circuit `Masking.domAnd` with more registers.
We did not compare the positions of the registers with the text of the original paper on
domain-oriented masking. Thus the theorems are about the circuits of this file.

## The gadget HPC2

The source is Algorithm 1 of Cassiers and Standaert. For two shares and for the two index pairs
`(i, j) = (0, 1)` and `(i, j) = (1, 0)`, with one random bit `r`:

* `u = ¬ a_i ∧ Reg[r]`;
* `v = b_j ⊕ r`;
* `c_i = Reg[a_i ∧ Reg[b_i]] ⊕ (Reg[u] ⊕ Reg[a_i ∧ Reg[v]])`.

The program computes each register of the algorithm separately. It has 12 registers. This agrees
with the number `4 d ^ 2 - 2 d` of Table 1 of the source for `d = 2`.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Algorithm 1.
* H. Groß, S. Mangard, T. Korak, *Domain-Oriented Masking*, TIS 2016.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Gates of the bit-level basis with registers -/

namespace RegBit

variable {inputCount : ℕ}

/-- Add a NOT gate. -/
def not (a : WireId) : BuildM (regSignature boolSignature) inputCount WireId :=
  emitL (.gate .not) [a]

/-- Add an XOR gate. -/
def xor (a b : WireId) : BuildM (regSignature boolSignature) inputCount WireId :=
  emitL (.gate .xor) [a, b]

/-- Add an AND gate. -/
def and (a b : WireId) : BuildM (regSignature boolSignature) inputCount WireId :=
  emitL (.gate .and) [a, b]

/-- Add a register. -/
def reg (a : WireId) : BuildM (regSignature boolSignature) inputCount WireId :=
  emitL .reg [a]

end RegBit

/-! ### The DOM AND with registers -/

/-- The program of the DOM AND with registers on the resharing terms. -/
def domAndRegBody : BuildM (regSignature boolSignature) (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← RegBit.and a₀ b₀
  let p₀₁ ← RegBit.and a₀ b₁
  let p₁₀ ← RegBit.and a₁ b₀
  let p₁₁ ← RegBit.and a₁ b₁
  let q₀₁ ← RegBit.xor p₀₁ z
  let q₁₀ ← RegBit.xor p₁₀ z
  let s₀₁ ← RegBit.reg q₀₁
  let s₁₀ ← RegBit.reg q₁₀
  let c₀ ← RegBit.xor p₀₀ s₀₁
  let c₁ ← RegBit.xor p₁₁ s₁₀
  pure [[c₀, c₁]]

/-- The first-order DOM AND with registers on the two resharing terms. -/
def domAndReg : RegisterCircuit (regSignature boolSignature) (Fin 2) (Fin 1) 2 2 :=
  (MaskedCircuit.build 2 2 2 1 1 domAndRegBody).withRegs

/-- The program of the DOM AND with registers on the resharing terms and on the output shares. -/
def domAndRegOutBody :
    BuildM (regSignature boolSignature) (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← RegBit.and a₀ b₀
  let p₀₁ ← RegBit.and a₀ b₁
  let p₁₀ ← RegBit.and a₁ b₀
  let p₁₁ ← RegBit.and a₁ b₁
  let q₀₁ ← RegBit.xor p₀₁ z
  let q₁₀ ← RegBit.xor p₁₀ z
  let s₀₁ ← RegBit.reg q₀₁
  let s₁₀ ← RegBit.reg q₁₀
  let c₀ ← RegBit.xor p₀₀ s₀₁
  let c₁ ← RegBit.xor p₁₁ s₁₀
  let d₀ ← RegBit.reg c₀
  let d₁ ← RegBit.reg c₁
  pure [[d₀, d₁]]

/-- The first-order DOM AND with registers on the two resharing terms and on the two output
shares. -/
def domAndRegOut : RegisterCircuit (regSignature boolSignature) (Fin 2) (Fin 1) 2 2 :=
  (MaskedCircuit.build 2 2 2 1 1 domAndRegOutBody).withRegs

/-! ### The gadget HPC2 with two shares -/

/-- One output share of the gadget HPC2 with two shares. The arguments are the wires of `a_i`,
`b_i`, `b_j`, and `r`. -/
def hpc2ShareM {inputCount : ℕ} (ai bi bj r : WireId) :
    BuildM (regSignature boolSignature) inputCount WireId := do
  let bi' ← RegBit.reg bi
  let p ← RegBit.and ai bi'
  let p' ← RegBit.reg p
  let na ← RegBit.not ai
  let r' ← RegBit.reg r
  let u ← RegBit.and na r'
  let u' ← RegBit.reg u
  let v ← RegBit.xor bj r
  let v' ← RegBit.reg v
  let w ← RegBit.and ai v'
  let w' ← RegBit.reg w
  let s ← RegBit.xor u' w'
  RegBit.xor p' s

/-- The program of the gadget HPC2 with two shares. -/
def hpc2Body : BuildM (regSignature boolSignature) (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let r ← freshRand (randId 2 2 0)
  let c₀ ← hpc2ShareM a₀ b₀ b₁ r
  let c₁ ← hpc2ShareM a₁ b₁ b₀ r
  pure [[c₀, c₁]]

/-- The gadget HPC2 with two shares (Cassiers and Standaert, Algorithm 1 with `d = 2`). -/
def hpc2 : RegisterCircuit (regSignature boolSignature) (Fin 2) (Fin 1) 2 2 :=
  (MaskedCircuit.build 2 2 2 1 1 hpc2Body).withRegs

end Masking
