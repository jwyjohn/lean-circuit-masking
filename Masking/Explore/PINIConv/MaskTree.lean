/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PairB2A

/-!
# A B2A with a choice of mask conversion

The inner circuit converts exactly the arithmetic masks. A pairwise
refresh pads its output for the final prefix addition. Recombination
uses the shrinking fold.
-/

@[expose] public section

namespace Masking.PINIConv

open Direct Rec PINIModQ

namespace MaskTree

variable {d k N : ℕ}

/-- The inner conversion, its refresh and the final addition. -/
def add (c : Circuit d k) (base z : ℕ) (rs xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ms ← first base z (d+1) c rs
  prefixM base ms xs

/-- The three independent tape blocks of the conversion. -/
def tape (c : Circuit d k) : ℕ :=
  d + (c.randCount + Direct.words k (d+1)) + foldWords d

/-- The head is the masked total. The tail contains the negatives of the masks. -/
def run (c : Circuit d k) (base z : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let rs ← freshRands base d
  let ns ← rs.mapM (Word.sub z)
  let ys ← add c base z rs xs
  let x ← fold base d ys
  pure (x :: ns)

/-- Use one zero for all negations and the extra share. -/
def body (c : Circuit d k) :
    BuildM (wordSignature k) (1*(d+1) + tape c) (List (List WireId)) := do
  let z ← Word.const 0
  let ds ← run c (randId 1 (d+1) 0) z (shareIds (d+1) 0)
  pure [ds]

/-- A B2A with one more share than the given A2B. -/
def lift (c : Circuit d k) : Circuit (d+1) k :=
  MaskedCircuit.build 1 (d+1) (d+1) 1 (tape c) (body c)

end MaskTree

/-- Convert the masks by the interval tree and use the compact adder at the root. -/
def strongPairB2A (n k : ℕ) : Rec.Circuit n k :=
  match n with
  | 0 => piniRecB2A 0 k
  | 1 => piniRecB2A 1 k
  | d+2 => MaskTree.lift (pairRecA2B (d+1) k)

end Masking.PINIConv
