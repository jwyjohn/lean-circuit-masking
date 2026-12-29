/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Program

/-!
# Modular addition with a linear carry loop

For `n,k ≥ 2` the sum and the subtraction use the same recurrence.
The sum refreshes its first operand. Smaller cases use `addQ`.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv PINIJoined

/-- The direct first carry and the remaining steps inside a larger program. -/
def carryM {k N : ℕ} (base : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ws ← iswMulM base xs ys
  let as ← xorSharesM xs ys
  let first ← shlSharesM ws
  let us ← secCarryM base as ws (k - 2) first
  xorSharesM as us

/-- Conditional subtraction using the linear carry recurrence. -/
def carryReduceQ (n k q : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (carryRand n k + selectRand n)
    (reductionBody n k q (carryRand n k) carryM)

/-- With at least two shares and bits, use linear addition for both operations.
The small cases share the circuit of `addQ`. -/
def carryAddQ (n k q : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  if k ≤ 1 ∨ n ≤ 1 then addQ n k q else
    seqCircuit (carryReduceQ n k q) (carryAdd n k) (carryAdd_wellFormed n k)

end Masking.PINIModQ
