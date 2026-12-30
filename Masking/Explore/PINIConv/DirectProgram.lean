/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecA2B
public import Masking.Explore.PINIModQ.Prefix

/-!
# Balanced conversion with a PINI addition

Both children keep their input positions. The addition refreshes its
first operand. The right operand begins with a block of zero wires.
The core can use this block to omit gates.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIJoined PINIModQ Rec

namespace Direct

variable {k N a b : ℕ}

/-- A prefix program and the number of gates it omits for a given zero prefix. -/
structure Core (k : ℕ) where
  /-- Saving relative to the embedded compact core. -/
  saved : ℕ → ℕ
  /-- The arguments are the random base, prefix length and two operand lists. -/
  run : ∀ {N : ℕ}, ℕ → ℕ → List WireId → List WireId →
    BuildM (wordSignature k) N (List WireId)

/-- The compact core runs `ksRounds k` rounds, with at least one at every width. -/
def dense (k : ℕ) : Core k := ⟨fun _ => 0, fun base _ => prefixM base⟩

/-- Convert the low block and apply the first stage of the PINI adder. -/
def first (base z n : ℕ) (c : Circuit a k) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let us ← call base c xs
  rowRefreshM base (us ++ List.replicate (n - a) z)

/-- The right block occupies the last positions of the second operand. -/
def Core.merge (op : Core k) (base z n : ℕ) (c : Circuit a k) (d : Circuit b k)
    (xs : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let us ← first base z n c (xs.take a)
  let vs ← call base d (xs.drop a)
  op.run base a us (List.replicate a z ++ vs)

/-- A split emits a single constant for both padding lists. -/
def Core.node (op : Core k) (n : ℕ) (c : Circuit a k) (d : Circuit b k) :
    BuildM (wordSignature k) N (List (List WireId)) := do
  let z ← Word.const 0
  let ys ← op.merge (randId 1 n 0) z n c d (shareIds n 0)
  pure [ys]

/-- One pairwise refresh followed by the prefix loop. -/
def words (k n : ℕ) : ℕ := n * (n - 1) / 2 + prefixRand n k

/-- The constant gate, refresh and core at one internal node. -/
def Core.gates (op : Core k) (n : ℕ) : ℕ :=
  1 + n * (n - 1) + (prefixGates n k - op.saved (n / 2))

end Direct

/-- Tape length of the balanced PINI conversion. -/
def piniRecA2BRand (n k : ℕ) := treeSum (Direct.words k) n

/-- Gate count of the balanced PINI conversion. -/
def piniRecA2BGates (n k : ℕ) := treeSum (Direct.dense k).gates n

/-- The two recursive calls have disjoint input blocks and independent tapes. -/
def Direct.Core.body {k : ℕ} (op : Direct.Core k) (n : ℕ) :
    BuildM (wordSignature k) (1 * n + piniRecA2BRand n k) (List (List WireId)) :=
  if _h : 2 ≤ n then
    op.node n
      (MaskedCircuit.build 1 (n / 2) (n / 2) 1 (piniRecA2BRand (n / 2) k) (op.body (n / 2)))
      (MaskedCircuit.build 1 (n - n / 2) (n - n / 2) 1 (piniRecA2BRand (n - n / 2) k)
        (op.body (n - n / 2)))
  else pure [shareIds n 0]
termination_by n
decreasing_by all_goals omega

/-- One word circuit for the entire balanced tree. -/
def Direct.Core.circuit {k : ℕ} (op : Direct.Core k) (n : ℕ) : Circuit n k :=
  MaskedCircuit.build 1 n n 1 (piniRecA2BRand n k) (op.body n)

/-- A2B with one compact PINI addition per split. -/
def piniRecA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  (Direct.dense k).circuit n

end Masking.PINIConv
