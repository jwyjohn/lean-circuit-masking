/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Adder

/-!
# Starting the carry loop at the first shifted product

The first carry word is the product of the operands shifted by one bit.
Compute it directly on shares. The remaining steps use the carry loop of
the secure addition. At width at least two this saves one multiplication
and one share-wise XOR in the core.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

/-- One product for the initial carry and one product per remaining step. -/
def carryRand (n k : ℕ) : ℕ := secAddRand n (k - 1)

/-- A shift layer follows the first product. -/
def carryBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + carryRand n k) (List (List WireId)) := do
  let base := randId 2 n 0
  let x := shareIds n 0
  let y := shareIds n 1
  let w ← iswMulM base x y
  let a ← xorSharesM x y
  let first ← shlSharesM w
  let u ← secCarryM base a w (k - 2) first
  let d ← xorSharesM a u
  pure [d]

/-- The addition core with a direct first carry. -/
def carryCore (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (carryRand n k) (carryBody n k)

/-- The direct first carry with a single refresh. Small parameters use
the share-wise operations of `piniAdd`. -/
def carryAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  if k ≤ 1 ∨ n ≤ 1 then piniAdd n k else
    seqCircuit (carryCore n k) (onFirst (fullRefresh n k))
      (onFirst_wellFormed (fullRefresh_wellFormed n k))

end Masking.PINIJoined
