/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked

/-!
# A gate basis with a table lookup

The word-level basis of the library has no table lookup.
This file adds one gate, `lookup`, to the word-level basis.

## The model

A lookup gate for a table with `2 ^ c` entries has `2 ^ c + 1` arguments: the address and all
entries. The value is the entry at the address. The gate uses the last `c` bits of the address.

The reasons for this model:

* The masked tables of the conversion algorithms contain random masks. Thus a gate with a fixed
  table as a parameter does not model them.
* Each table entry is a wire. Thus the adversary can probe each memory cell, the address, and the
  result. The steps that compute the table are usual gates, and the adversary can probe them.
* A lookup as a subcircuit of XOR gates and AND gates has intermediate values that a memory read
  does not have. Then a security statement would be about a different algorithm.

A probe on the lookup gate gives the entry that the gate reads. It does not give the other
entries. This is the usual model of a memory read in the probing model without glitches.

## Main definitions

* `Masking.TableOp`, `Masking.tableSignature K c`, `Masking.tableInterp K c`: the basis for words
  with `K` bits and tables with `2 ^ c` entries.
* `Masking.Tab`: short names for the gates.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- Operations of the word-level basis with a table lookup. -/
inductive TableOp (K c : ℕ) where
  /-- An operation of the word-level basis. -/
  | word (op : WordOp K)
  /-- A read of a table with `2 ^ c` entries. -/
  | lookup
  deriving DecidableEq

/-- The word-level signature with a table lookup. The arguments of `lookup` are the address and
the `2 ^ c` table entries. -/
abbrev tableSignature (K c : ℕ) : Signature where
  Op := TableOp K c
  Arity
    | .word op => (wordSignature K).Arity op
    | .lookup => 2 ^ c + 1

/-- The interpretation of the word-level basis with a table lookup. -/
def tableInterp (K c : ℕ) : Interpretation (tableSignature K c) (BitVec K)
  | .word op, x => wordInterp K op x
  | .lookup, x =>
      x ⟨(x ⟨0, Nat.succ_pos _⟩).toNat % 2 ^ c + 1,
        Nat.succ_lt_succ (Nat.mod_lt _ (Nat.two_pow_pos c))⟩

/-- The value of a lookup gate: the entry at the address. -/
theorem tableInterp_lookup (K c : ℕ) (addr : BitVec K) (entry : ℕ → BitVec K) :
    tableInterp K c .lookup
      (fun i => if i.val = 0 then addr else entry (i.val - 1)) = entry (addr.toNat % 2 ^ c) := by
  simp [tableInterp]

namespace Tab

variable {K c N : ℕ}

/-- Add a constant gate. -/
def const (v : BitVec K) : BuildM (tableSignature K c) N WireId := emitL (.word (.const v)) []

/-- Add a left shift gate. -/
def shl (a : WireId) (s : ℕ) : BuildM (tableSignature K c) N WireId := emitL (.word (.shl s)) [a]

/-- Add a right shift gate. -/
def shr (a : WireId) (s : ℕ) : BuildM (tableSignature K c) N WireId := emitL (.word (.shr s)) [a]

/-- Add an XOR gate. -/
def xor (a b : WireId) : BuildM (tableSignature K c) N WireId := emitL (.word .xor) [a, b]

/-- Add an AND gate. -/
def and (a b : WireId) : BuildM (tableSignature K c) N WireId := emitL (.word .and) [a, b]

/-- Add an addition gate. -/
def add (a b : WireId) : BuildM (tableSignature K c) N WireId := emitL (.word .add) [a, b]

/-- Add a subtraction gate. -/
def sub (a b : WireId) : BuildM (tableSignature K c) N WireId := emitL (.word .sub) [a, b]

/-- Add a lookup gate with the address `a` in the table `ts`. -/
def lookup (a : WireId) (ts : List WireId) : BuildM (tableSignature K c) N WireId :=
  emitL .lookup (a :: ts)

end Tab

end Masking
