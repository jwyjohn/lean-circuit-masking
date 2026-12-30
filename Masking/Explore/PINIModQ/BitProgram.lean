/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Threshold
public import Masking.Explore.PINIModQ.RecA2B

/-!
# Boolean programs for public comparisons

The two sums use independent tapes. The interval circuit refreshes
their XOR once and extracts the high bit on each share.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIConv PINIJoined

variable {k N : ℕ}

/-- Add the public bias to a sharing using an existing zero wire. -/
def biasedM (c base z : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let b ← Word.const (bias k c)
  prefixM base xs (onesShares z b xs.length)

/-- Combine the two sums before extracting their high bits. -/
def windowM (q base z : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let a ← biasedM (lo q) base z xs
  let b ← biasedM (hi q) base z xs
  xorSharesM a b

/-- One extra pair mask per pair of shares protects the result. -/
def bitRand (n r : ℕ) := r + n*(n-1)/2

/-- Supply the zero wire, refresh the result and extract the high bit. -/
def bitBody (n k r : ℕ)
    (f : ℕ → ℕ → List WireId →
      BuildM (wordSignature k) (1*n + bitRand n r) (List WireId)) :
    BuildM (wordSignature k) (1*n + bitRand n r) (List (List WireId)) := do
  let z ← Word.const 0
  let a ← f (randId 1 n 0) z (shareIds n 0)
  let b ← rowRefreshM (randId 1 n 0) a
  let y ← b.mapM fun j => Word.shr j (k-1)
  pure [y]

/-- Compare a Boolean sharing with a public threshold by a biased sum. -/
def geConst (n k c : ℕ) : Rec.Circuit n k :=
  MaskedCircuit.build 1 n n 1 (bitRand n (prefixRand n k))
    (bitBody n k (prefixRand n k) (biasedM c))

/-- Test membership in the rounding interval on a Boolean sharing. -/
def intervalQ (n k q : ℕ) : Rec.Circuit n k :=
  MaskedCircuit.build 1 n n 1 (bitRand n (2*prefixRand n k))
    (bitBody n k (2*prefixRand n k) (windowM q))

/-- Decode the rounded bit of the sum modulo a public modulus.
An empty input has empty output and needs no operations. -/
def decodeQ (n k q : ℕ) : Rec.Circuit n k :=
  if n = 0 then recA2BQ n k q
  else seqCircuit (intervalQ n k q) (recA2BQ n k q) (recA2BQ_wellFormed n k q)

end Masking.PINIModQ
