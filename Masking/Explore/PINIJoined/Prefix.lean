/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Direct
public import Masking.Explore.PINIConv.KSBounds

/-!
# Prefix addition with a refresh of one operand

The first operand passes through a full refresh. The second operand
enters the prefix adder unchanged. At most one share or at most one bit
requires only a share-wise operation.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

/-- Apply a unary circuit to operand zero before the prefix addition. -/
def prefixAfter {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (h : c.WellFormed) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  seqCircuit (ksSecAdd n k) (onFirst c) (onFirst_wellFormed h)

/-- Add two Boolean sharings. Use one full refresh before the prefix circuit
when both the share count and the width are at least two. -/
def ksPiniAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  if k ≤ 1 ∨ n ≤ 1 then piniAdd n k
  else prefixAfter (fullRefresh n k) (fullRefresh_wellFormed n k)

end Masking.PINIJoined
