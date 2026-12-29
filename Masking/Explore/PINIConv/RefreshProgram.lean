/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecProgram
public import Masking.Explore.PINIConv.RecB2AProgram

/-!
# Prefix addition with a refresh circuit as a parameter

Append a fresh copy of the supplied circuit after each shift of the
propagate sharing. The last round computes only the generate sharing.
The program takes no constant wires. The standalone circuit includes
the zero gate of the standard two-input simulation interface.
-/

@[expose] public section

namespace Masking.PINIConv

namespace RefreshKS

variable {k n N : ℕ} (c : Rec.Circuit n k)

/-- Shift the propagate shares, refresh them and multiply by the original shares. -/
def prop (base d : ℕ) (ps : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let qs ← shlSharesByM d ps
  let rs ← Rec.call base c qs
  iswMulM base ps rs

/-- Start at round index `i`, run `m` full rounds and return the final generate shares. -/
def loop (base : ℕ) : ℕ → ℕ → List WireId → List WireId →
    BuildM (wordSignature k) N (List WireId)
  | 0, i, ps, gs => ksGenM base (2 ^ i) ps gs
  | m + 1, i, ps, gs => do
      let gs' ← ksGenM base (2 ^ i) ps gs
      let ps' ← prop c base (2 ^ i) ps
      loop base m (i + 1) ps' gs'

/-- The complete addition in an arbitrary program state. -/
def add (base : ℕ) (xs ys : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let ps ← xorSharesM xs ys
  let gs ← iswMulM base xs ys
  let ds ← loop c base (ksRounds k - 1) 0 ps gs
  let cs ← shlSharesByM 1 ds
  xorSharesM ps cs

/-- Gate cost of a full round. -/
def roundGates : ℕ := 2 * iswGates n + 3 * n + c.size

/-- Tape length for a full round. -/
def roundRand : ℕ := 2 * (n * (n - 1) / 2) + c.randCount

/-- Gates in the embedded addition. -/
def gates : ℕ :=
  n + iswGates n + ((ksRounds k - 1) * roundGates c + (iswGates n + 2 * n)) + n + n

/-- Random words in the embedded addition. -/
def words : ℕ :=
  n * (n - 1) / 2 + ((ksRounds k - 1) * roundRand c + n * (n - 1) / 2)

/-- Run the addition on the two input banks after the common initial zero gate. -/
def body : BuildM (wordSignature k) (2 * n + words c) (List (List WireId)) := do
  let _ ← Word.const 0
  let ds ← add c (randId 2 n 0) (shareIds n 0) (shareIds n 1)
  pure [ds]

/-- The two-input prefix circuit with a chosen propagate refresh. -/
def circuit : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (words c) (body c)

end RefreshKS

/-- Prefix addition with an inlined pairwise XOR refresh in each nonfinal round. -/
def xorRefreshAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  RefreshKS.circuit (fullRefresh n k)

/-- The embedded pairwise adder ignores the parent zero. It adds no constant
outside its refresh parameter. The `fullRefresh` instance adds none. -/
def xorRefreshAdder (k : ℕ) : Rec.Adder k :=
  ⟨fun n => RefreshKS.gates (fullRefresh n k), fun n base _ => RefreshKS.add (fullRefresh n k) base⟩

/-- Balanced A2B with pairwise refreshes at all propagate updates. -/
def xorRecA2B (n k : ℕ) : Rec.Circuit n k := (xorRefreshAdder k).a2b n

/-- Balanced B2A with pairwise refreshes at all propagate updates. -/
def xorRecB2A (n k : ℕ) : Rec.Circuit n k := (xorRefreshAdder k).b2a n

end Masking.PINIConv
