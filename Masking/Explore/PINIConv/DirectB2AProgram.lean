/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectCost

/-!
# Converting the random masks and recombining with a partial pairwise refresh

For a mask list of length d, use the balanced conversion on exactly d
inputs. Pad the result for the addition to the original Boolean input.
The final refresh visits each pair with upper index at least three
once. Each finished last share stays fixed during all shorter calls.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIModQ

namespace Direct

variable {k N : ℕ}

/-- Number of fresh pairs for the fold of d + 1 shares. -/
def foldWords (d : ℕ) := (d + 1) * d / 2 - 3

/-- Recombine d + 1 words, leaving a final block of at most three for a bare XOR. -/
def fold (base : ℕ) : ℕ → List WireId → BuildM (wordSignature k) N WireId
  | 0, xs => recombineM base 0 xs
  | d + 1, xs =>
    if d ≤ 1 then recombineM base 0 xs else do
      let ys ← refreshLastM base xs
      let b ← getWire ys (d + 1)
      let a ← fold base d (ys.take (d + 1))
      Word.xor a b

/-- Number of masks for the conversion, row refresh and compact core. -/
def sumWords (d k : ℕ) := piniRecA2BRand d k + words k (d + 1)

/-- Convert the arithmetic masks, refresh that operand and add the Boolean input. -/
def addMasks (base z d : ℕ) (rs xs : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let ms ← first base z (d + 1) (piniRecA2B d k) rs
  prefixM base ms xs

/-- The arithmetic output starts with the masked total and ends with the negative masks. -/
def convert (base z d : ℕ) (xs : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let rs ← freshRands base d
  let ns ← rs.mapM (Word.sub z)
  let ys ← addMasks base z d rs xs
  let a ← fold base d ys
  pure (a :: ns)

end Direct

/-- Gate cost of the conversion, including the common zero gate. -/
def piniRecB2AGates (n k : ℕ) : ℕ :=
  if 2 ≤ n then piniRecA2BGates (n - 1) k + (Direct.dense k).gates n +
    2 * ((n - 1) + Direct.foldWords (n - 1)) else 0

/-- Random words for the masks, their conversion, the addition and the fold. -/
def piniRecB2ARand (n k : ℕ) : ℕ :=
  if 2 ≤ n then n - 1 + Direct.sumWords (n - 1) k + Direct.foldWords (n - 1) else 0

/-- The empty and singleton cases are wiring only. -/
def piniRecB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + piniRecB2ARand n k) (List (List WireId)) :=
  if 2 ≤ n then do
    let z ← Word.const 0
    let ds ← Direct.convert (randId 1 n 0) z (n - 1) (shareIds n 0)
    pure [ds]
  else pure [shareIds n 0]

/-- Boolean to arithmetic conversion with the balanced PINI mask conversion. -/
def piniRecB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (piniRecB2ARand n k) (piniRecB2ABody n k)

end Masking.PINIConv
