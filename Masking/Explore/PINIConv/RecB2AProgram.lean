/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecProgram
public import Masking.Explore.PINIConv.B2AProgram

/-!
# Boolean to arithmetic conversion with one balanced call

The random words and a single zero form an arithmetic sharing of their
sum. Convert it to Boolean shares and add the input once. Recombine and
return the result with the additive inverses of the random words.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

variable {k N : ℕ}

/-- Convert the mask sum and add it to the input sharing. -/
def Adder.addMasks (op : Adder k) (base : ℕ) (z : WireId) (n : ℕ) (rs xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ms ← call base (op.a2b n) (z :: rs)
  op.add n base z xs ms

/-- Generate the masks, add the mask sum, then recombine. -/
def Adder.convert (op : Adder k) (base : ℕ) (z : WireId) (d : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let rs ← freshRands base d
  let ns ← rs.mapM (Word.sub z)
  let ys ← op.addMasks base z (d + 1) rs xs
  let a ← recombineM base (ksB2ALayers (d + 1)) ys
  pure (a :: ns)

/-- Gates of the balanced call, final addition, zero, inverses, refreshes and XOR fold. -/
def Adder.b2aGates (op : Adder k) (n : ℕ) : ℕ :=
  if 2 ≤ n then treeSum op.nodeGates n + op.size n + 1 +
    2 * ((ksB2ALayers n + 1) * (n - 1)) else 0

end Rec

/-- Exact gate count for the conversion with one balanced call. -/
def recB2AGates (n k : ℕ) : ℕ :=
  if 2 ≤ n then recA2BGates n k + ksAddGates n (ksRounds k) + 1 +
    2 * ((ksB2ALayers n + 1) * (n - 1)) else 0

/-- Number of random words in all four stages. -/
def recB2ARand (n k : ℕ) : ℕ :=
  if 2 ≤ n then (n - 1) + (recA2BRand n k + ksAddRand n (ksRounds k)) +
    ksB2ALayers n * (n - 1) else 0

/-- At a nonleaf the outer zero serves the inverses, the head of the mask
list and the final adder interface. Each internal A2B node has its own zero. -/
def Rec.Adder.b2aBody {k : ℕ} (op : Rec.Adder k) (n : ℕ) :
    BuildM (wordSignature k) (1 * n + recB2ARand n k) (List (List WireId)) :=
  if 2 ≤ n then do
    let z ← Word.const 0
    let ds ← op.convert (randId 1 n 0) z (n - 1) (shareIds n 0)
    pure [ds]
  else pure [shareIds n 0]

/-- Full B2A circuit with the selected program at every addition. -/
def Rec.Adder.b2a {k : ℕ} (op : Rec.Adder k) (n : ℕ) : Rec.Circuit n k :=
  MaskedCircuit.build 1 n n 1 (recB2ARand n k) (op.b2aBody n)

/-- Balanced B2A program with the original prefix addition. -/
def recB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + recB2ARand n k) (List (List WireId)) :=
  (Rec.prefixAdder k).b2aBody n

/-- Boolean to arithmetic conversion by a recursive A2B and one final prefix addition. -/
def recB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (recB2ARand n k) (recB2ABody n k)

end Masking.PINIConv
