/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactComparison
public import Masking.Explore.PINIConv.Compose

/-!
# Modular addition of Boolean sharings

The compact prefix loop computes the sum and the difference with the
modulus. The selection uses the original difference in the XOR with the
sum. A fresh sharing of the difference supplies the sign and the final XOR.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv PINIJoined

variable {k N : ℕ}

/-- Run the core of the compact adder on two lists in a larger program. -/
def prefixM (base : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ps ← xorSharesM xs ys
  let gs ← iswMulM base xs ys
  let ds ← compactLoopM base (ksRounds k - 1) 1 ps gs
  let cs ← shlSharesM ds
  xorSharesM ps cs

/-- Gate count of one embedded prefix addition. -/
def prefixGates (n k : ℕ) : ℕ :=
  6 * n ^ 2 + n + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n)

/-- Random word count of one embedded prefix addition. -/
def prefixRand (n k : ℕ) : ℕ := ksAddRand n (ksRounds k)

/-- Replicate the high bit of each share across the word. -/
def signM (ds : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let bits ← ds.mapM fun d => Word.shr d (k - 1)
  bits.mapM Word.neg

/-- Select the sum when the difference has its high bit set. -/
def selectM (base : ℕ) (ss ds : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let delta ← xorSharesM ss ds
  let fresh ← rowRefreshM base ds
  let mask ← signM fresh
  let prod ← iswMulM base mask delta
  xorSharesM fresh prod

/-- Compute a difference from a public constant and select one of the two sharings.
The wire `z` holds zero. -/
def reduceWithM
    (adder : ℕ → List WireId → List WireId → BuildM (wordSignature k) N (List WireId))
    (base z q : ℕ) (ss : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let c ← Word.const (-(BitVec.ofNat k q))
  let ds ← adder base ss (onesShares z c ss.length)
  selectM base ss ds

/-- Use the compact prefix loop in the conditional subtraction. -/
def reduceM (base z q : ℕ) (ss : List WireId) :
    BuildM (wordSignature k) N (List WireId) :=
  reduceWithM prefixM base z q ss

/-- Selection uses one pair refresh and one ISW multiplication. -/
def selectRand (n : ℕ) : ℕ := 2 * (n * (n - 1) / 2)

/-- Random words for one conditional subtraction. -/
def reduceRand (n k : ℕ) : ℕ := prefixRand n k + selectRand n

/-- Gates for one conditional subtraction with a zero wire available. -/
def reduceGates (n k : ℕ) : ℕ :=
  1 + prefixGates n k + (4 * n + n * (n - 1) + iswGates n)

/-- A standalone reduction with the initial zero and a chosen adder. -/
def reductionBody (n k q r : ℕ)
    (adder : ℕ → List WireId → List WireId →
      BuildM (wordSignature k) (1 * n + (r + selectRand n)) (List WireId)) :
    BuildM (wordSignature k) (1 * n + (r + selectRand n)) (List (List WireId)) := do
  let z ← Word.const 0
  let ys ← reduceWithM adder (randId 1 n 0) z q (shareIds n 0)
  pure [ys]

/-- The prefix reduction allocates its own zero gate. -/
def reduceBody (n k q : ℕ) :
    BuildM (wordSignature k) (1 * n + reduceRand n k) (List (List WireId)) :=
  reductionBody n k q (prefixRand n k) prefixM

/-- Reduce a Boolean sharing with XOR below `2 * q` for `0 < q` and `2 * q ≤ 2 ^ k`. -/
def reduceQ (n k q : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (reduceRand n k) (reduceBody n k q)

/-- Add two Boolean sharings with XORs below `q` modulo `q` for `0 < q` and `2 * q ≤ 2 ^ k`. -/
def addQ (n k q : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  seqCircuit (reduceQ n k q) (compactAdd n k) (compactAdd_wellFormed n k)

end Masking.PINIModQ
