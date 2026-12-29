/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectBounds

/-!
# Reusing propagate wires in a sparse merge

The right operand is zero on the first block. Reuse the refreshed left
wires there and emit XOR gates only on the remaining positions.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Direct

open PINIJoined

/-- A share-wise XOR with the first block of the right operand omitted. -/
def propagate {k N : ℕ} (a : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let tail ← xorSharesM (xs.drop a) (ys.drop a)
  pure (xs.take a ++ tail)

/-- The compact core with an initial propagate list specialized to zero padding. -/
def sparse (k : ℕ) : Core k where
  saved := id
  run base a xs ys := do
    let ps ← propagate a xs ys
    let gs ← iswMulM base xs ys
    let ds ← compactLoopM base (ksRounds k - 1) 1 ps gs
    let cs ← shlSharesM ds
    xorSharesM ps cs

end Direct

/-- Balanced A2B omitting one XOR for each padded position on the right. -/
def sparseRecA2B (n k : ℕ) : Rec.Circuit n k := (Direct.sparse k).circuit n

end Masking.PINIConv
