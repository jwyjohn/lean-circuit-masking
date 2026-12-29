/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSProgram

/-!
# Boolean to arithmetic conversion by prefix addition

Start the prefix addition fold with the Boolean input. Add each of the fresh
words after sharing it into Boolean shares. Return the XOR of the result and
the additive inverses of the fresh words. For four or more shares, refresh
before the XOR chain. Each refresh uses a separate block of random words.
With at most three shares, the total and at most one share determine each XOR.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

/-- The number of refreshes before recombination of `n` shares. -/
def ksB2ALayers (n : ℕ) : ℕ := if n ≤ 3 then 0 else n - 1

/-- The initial masks and the addition fold together use as many words as
`ksCgvA2B`. Each refresh layer uses another `n - 1` words. -/
def ksB2ARand (n k : ℕ) : ℕ := ksCgvRand n k + ksB2ALayers n * (n - 1)

/-- Gate count before the initial constant is counted. -/
def ksB2AGates (n k : ℕ) : ℕ :=
  (n - 1) + (n - 1) * (2 * (n - 1) + ksAddGates n (ksRounds k)) +
    (ksB2ALayers n * (2 * (n - 1)) + (n - 1))

section

variable {k N : ℕ}

/-- Refresh a nonempty list of valid shares for the given number of layers,
then fold XOR from the first share. -/
def recombineM (base : ℕ) : ℕ → List WireId → BuildM (wordSignature k) N WireId
  | 0, xs => do
      let a ← getWire xs 0
      xs.tail.foldlM (fun c b => Word.xor c b) a
  | m + 1, xs => do
      let ys ← refreshLastM base xs
      recombineM base m ys

/-- Given a valid zero wire `z`, a known Boolean sharing of length `d + 1`
and space on the tape, add `d` fresh words. Return the recombined sum
followed by `z` minus each fresh word. -/
def ksB2AM (base : ℕ) (z : WireId) (d layers : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let rs ← freshRands base d
  let ns ← rs.mapM (Word.sub z)
  let ys ← ksAddAllM base z (d + 1) rs xs
  let a ← recombineM base layers ys
  pure (a :: ns)

end

/-- One zero gate supplies the subtractions and the resharings. -/
def ksB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + ksB2ARand n k) (List (List WireId)) := do
  let z ← Word.const 0
  match n with
  | 0 => pure [[]]
  | d + 1 =>
    let out ← ksB2AM (randId 1 (d + 1) 0) z d (ksB2ALayers (d + 1)) (shareIds (d + 1) 0)
    pure [out]

/-- A Boolean to arithmetic circuit on `n` shares of width `k`. -/
def ksB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (ksB2ARand n k) (ksB2ABody n k)

end Masking.PINIConv
