/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Prefix

/-!
# Prefix addition with XOR refreshes inside the loop

Each full round refreshes the shifted propagate sharing with one mask
per pair of shares. Each row XORs its share with its incident masks.
The last round updates only the generate sharing. No constant is needed.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

variable {k N : ℕ}

/-- For distinct endpoints `i,j < n`, return the position of their unordered
pair in the ISW list. In every other case return the list length. -/
def pairOffset (n i j : ℕ) : ℕ := (iswPairs n).idxOf (min i j, max i j)

/-- Accumulate the incident pair masks into one share in increasing column order. -/
def refreshRowM (n offset : ℕ) (xs : List WireId) (i : ℕ) :
    BuildM (wordSignature k) N WireId := do
  let a ← getWire xs i
  let js := (List.range n).filter (· ≠ i)
  let rs := js.map fun j => offset + pairOffset n i j
  rs.foldlM (fun c r => Word.xor c r) a

/-- Allocate a fresh block of pair masks and form one XOR chain per row. -/
def rowRefreshM (base : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := fun s =>
  let n := xs.length
  let (_, u) := freshRands base (n * (n - 1) / 2) s
  (List.range n).mapM (refreshRowM n (base + s.nextRand) xs) u

/-- Shift, refresh by XOR and multiply by the current propagate sharing. -/
def compactPropM (base d : ℕ) (ps : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let qs ← shlSharesByM d ps
  let rs ← rowRefreshM base qs
  iswMulM base ps rs

/-- Perform `m` full rounds and a final generate update. -/
def compactLoopM (base : ℕ) : ℕ → ℕ → List WireId → List WireId →
    BuildM (wordSignature k) N (List WireId)
  | 0, d, ps, gs => ksGenM base d ps gs
  | m + 1, d, ps, gs => do
    let gs' ← ksGenM base d ps gs
    let ps' ← compactPropM base d ps
    compactLoopM base m (2 * d) ps' gs'

/-- The adder core uses the same number of pair masks as the prefix circuit. -/
def compactBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + ksAddRand n (ksRounds k)) (List (List WireId)) := do
  let base := randId 2 n 0
  let xs := shareIds n 0
  let ys := shareIds n 1
  let ps ← xorSharesM xs ys
  let gs ← iswMulM base xs ys
  let ds ← compactLoopM base (ksRounds k - 1) 1 ps gs
  let cs ← shlSharesM ds
  let zs ← xorSharesM ps cs
  pure [zs]

/-- Prefix core with linear refreshes for the shifted propagate sharings. -/
def compactCore (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (ksAddRand n (ksRounds k)) (compactBody n k)

/-- Use the compact core after refreshing the first operand. -/
def compactAfter {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (h : c.WellFormed) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  seqCircuit (compactCore n k) (onFirst c) (onFirst_wellFormed h)

/-- Use the compact prefix adder for nontrivial parameters. -/
def compactAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  if k ≤ 1 ∨ n ≤ 1 then piniAdd n k
  else compactAfter (fullRefresh n k) (fullRefresh_wellFormed n k)

end Masking.PINIJoined
