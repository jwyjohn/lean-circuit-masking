/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures

/-!
# A serial conversion with no fresh randomness

For secret `x = a + r`, store bit `i` of `x ⊕ r` and bit `i` of `x ⊕ a` as separate
words. The difference of two adjacent bits of `r` masks the carry update.
The low bits of `x ⊕ r` accumulate in an output word.
-/

@[expose] public section

namespace Masking.A2BCostAlt.Serial

variable {k : ℕ}

/-- A builder whose only inputs are the two arithmetic shares. -/
abbrev Builder (k : ℕ) := BuildM (wordSignature k) (1 * 2 + 0)

/-- Registers for the current bit. -/
structure Registers where
  /-- Constant one. -/
  one : WireId
  /-- Bit of the second share. -/
  r : WireId
  /-- Bit of the secret XOR the second share. -/
  u : WireId
  /-- Bit of the secret XOR the first share. -/
  v : WireId
  /-- Low bits of the first output share. -/
  acc : WireId

/-- Extract bit `j` of an input share. -/
def extract (a one : WireId) (j : ℕ) : Builder k WireId := do
  let b ← Word.shr a j
  Word.and b one

/-- Advance from bit `j-1` to bit `j`. -/
def next (s : Registers) (j : ℕ) : Builder k Registers := do
  let r ← extract 1 s.one j
  let a ← extract 0 s.one j
  let d ← Word.xor s.r r
  let b ← Word.or s.v d
  let t ← Word.xor s.u d
  let c ← Word.and s.v t
  let v ← Word.xor b c
  let h ← Word.xor a s.r
  let w ← Word.xor h v
  let u ← Word.xor w d
  let z ← Word.shl u j
  let acc ← Word.or s.acc z
  pure ⟨s.one,r,u,v,acc⟩

/-- Compute through position `i`, starting with the low input bits. -/
def loop : ℕ → Builder k Registers
  | 0 => do
    let one ← Word.const 1
    let r ← Word.and 1 one
    let a ← Word.and 0 one
    pure ⟨one,r,a,r,a⟩
  | i+1 => do
    let s ← loop i
    next s (i+1)

/-- Build the serial conversion and retain the input mask. -/
def body (k : ℕ) : Builder k (List (List WireId)) := do
  let s ← loop (k-1)
  pure [[s.acc,1]]

/-- The serial arithmetic to Boolean conversion. -/
def circuit (k : ℕ) := MaskedCircuit.build 1 2 2 1 0 (body k)

/-- The conversion has zero fresh inputs. -/
theorem randCount (k : ℕ) : (circuit k).randCount = 0 := rfl

/-- Keep the low `m+1` bits and clear all higher positions of both outputs. -/
def lowBody (k m : ℕ) : Builder k (List (List WireId)) := do
  let s ← loop m
  let mask ← Word.const ((BitVec.allOnes (m+1)).setWidth k)
  let r ← Word.and 1 mask
  pure [[s.acc,r]]

/-- A fixed number of gates for a fixed number of requested bits. -/
def low (k m : ℕ) := MaskedCircuit.build 1 2 2 1 0 (lowBody k m)

/-- Forward both shares when the sum cannot have a visible carry. -/
def forward (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 (pure [[0,1]])

end Masking.A2BCostAlt.Serial
