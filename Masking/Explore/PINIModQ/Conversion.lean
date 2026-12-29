/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Program
public import Masking.Gadgets.ModQ.Transfer

/-!
# Residue inputs and the modular conversion program

The decoder sums the natural values before reduction. A valid input
has a canonical residue in every port. The circuit shares each input
word afresh, then combines the sharings from right to left.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV

/-- Decode to the canonical representative of the sum modulo `q` when `0 < q ≤ 2 ^ k`. -/
def residueEncoding (n k q : ℕ) : Encoding n (BitVec k) where
  decode x := BitVec.ofNat k ((∑ i, (x i).toNat) % q)

/-- Every input word represents a canonical residue. -/
def ResidueShares {n k : ℕ} (q : ℕ) (x : Fin n → BitVec k) : Prop :=
  ∀ i, (x i).toNat < q

/-- One internal modular addition uses the prefix core on fresh operands. -/
def combineM {k N : ℕ} (base z q : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ss ← prefixM base xs ys
  reduceM base z q ss

/-- For `n > 0`, share each word into `n` parts and fold from the last word to the first. -/
def foldM {k N : ℕ} (base z n q : ℕ) :
    WireId → List WireId → BuildM (wordSignature k) N (List WireId)
  | a, [] => reshareM base z n a
  | a, b :: rest => do
    let xs ← reshareM base z n a
    let ys ← foldM base z n q b rest
    combineM base z q xs ys

/-- Use one sharing per input word. An empty input returns an empty list. -/
def convertM {k N : ℕ} (base z q : ℕ) :
    List WireId → BuildM (wordSignature k) N (List WireId)
  | [] => pure []
  | a :: rest => foldM base z (rest.length + 1) q a rest

/-- Gates for `m + 1` words with `n > 0` shares in each Boolean sharing. -/
def foldGates (n k m : ℕ) : ℕ :=
  2 * (n - 1) + m * (2 * (n - 1) + prefixGates n k + reduceGates n k)

/-- For `n > 0`, random words for `m + 1` input words and `m` modular additions. -/
def foldRand (n k m : ℕ) : ℕ :=
  (n - 1) + m * ((n - 1) + prefixRand n k + reduceRand n k)

/-- A single zero gate serves all the resharings and constant operands. -/
def a2bQBody (n k q : ℕ) :
    BuildM (wordSignature k) (1 * n + foldRand n k (n - 1)) (List (List WireId)) := do
  let z ← Word.const 0
  let ys ← convertM (randId 1 n 0) z q (shareIds n 0)
  pure [ys]

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, convert arithmetic shares below `q` to a
Boolean sharing of their canonical sum modulo `q`. -/
def a2bQ (n k q : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (foldRand n k (n - 1)) (a2bQBody n k q)

end Masking.PINIModQ
