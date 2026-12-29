/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Conversion
public import Masking.Gadgets.KoggeStone.Carry

/-!
# Prefix addition and conversion for each number of shares

The secure addition `secAdd n k` of the tree uses the carry recursion of Goubin. It has `k - 1`
steps, and its gate count is linear in `k`. This file gives a secure addition with the recursion of
Kogge and Stone on shares. It has `ksRounds k` rounds, and `ksRounds k` is of the order `log k`.

## The algorithm

The inputs are two Boolean sharings `x` and `y` with `n` shares. The recursion is the recursion
`ksP`, `ksG` of the module `Masking.Gadgets.KoggeStone.Carry`:

* `P = x ⊕ y` share by share, and `G = SecAnd(x, y)`.
* Round `i` with the shift `d = 2 ^ i`: `G ← G ⊕ SecAnd(P, G <<< d)`, and then
  `P ← SecAnd(P, Refresh(P <<< d))`. The last round does not change `P`.
* The output is `x ⊕ y ⊕ (G <<< 1)` share by share.

`SecAnd` is the ISW multiplication `iswMulM`. The shifts and the XORs are share by share.

`Refresh` is the ISW multiplication with a constant sharing of the word with all bits one. Its
output is a new sharing of the same secret. The reason for the refresh: the two inputs of
`SecAnd(P, P <<< d)` are functions of the same sharing. Without the refresh, one probe in this
multiplication can need two shares of `P`. The check by evaluation in the test module
`MaskingTest.Explore.PINIConv.KS` shows what occurs without the refresh for small parameters.

Each nonfinal round uses three ISW multiplications. The final round reads both
words and updates only the generate word with one ISW multiplication. With
constants supplied, the refresh costs `3 * n ^ 2 - 2 * n` gates. A pairwise
XOR refresh uses `n * (n - 1)` gates for the same number of random words.
The simulation here covers the multiplication with the constant sharing.

## Source

This project extends the first-order recursion in `Masking.Gadgets.KoggeStone.Carry` to arbitrary
share counts. The refresh by an ISW multiplication is a choice of this project. The project
could not compare this construction with the FSE 2015 paper of Coron, Großschädl, Tibouchi
and Vadnala.

## Main definitions

* `Masking.PINIConv.ksAddM` runs `max R 1` rounds as a program.
* `Masking.PINIConv.ksAdd n k R` runs `max R 1` rounds as a circuit.
* `Masking.PINIConv.ksSecAdd n k`: the circuit with `ksRounds k` rounds.
* `Masking.PINIConv.ksA2BM`, `Masking.PINIConv.ksCgvA2B n k`: the conversion from arithmetic masking
  to Boolean masking with this addition. Its structure is the structure of `cgvA2B`.
* `Masking.PINIConv.ksAddGates`, `Masking.PINIConv.ksAddRand`, `Masking.PINIConv.ksCgvGates`,
  `Masking.PINIConv.ksCgvRand`: the costs.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

section Program

variable {k inputCount : ℕ}

/-- Shift each share by `d` bits to the left. -/
def shlSharesByM (d : ℕ) (xs : List WireId) : BuildM (wordSignature k) inputCount (List WireId) :=
  xs.mapM fun x => Word.shl x d

/-- A constant sharing with `n` shares. The wire `o` is the first share. The wire `z` is each other
share. If `o` has all bits one and `z` is zero, then the secret has all bits one, for `1 ≤ n`. -/
def onesShares (z o : WireId) : ℕ → List WireId
  | 0 => []
  | n + 1 => o :: List.replicate n z

/-- The update of the generate word: `G ⊕ SecAnd(P, G <<< d)`. -/
def ksGenM (base d : ℕ) (ps gs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let hs ← shlSharesByM d gs
  let us ← iswMulM base ps hs
  xorSharesM gs us

/-- The update of the propagate word: `SecAnd(P, Refresh(P <<< d))`. The refresh is the ISW
multiplication with the constant sharing `onesShares z o`. -/
def ksPropM (base : ℕ) (z o : WireId) (d : ℕ) (ps : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let qs ← shlSharesByM d ps
  let rs ← iswMulM base qs (onesShares z o ps.length)
  iswMulM base ps rs

/-- The rounds that change both words. The shift starts at `d`, and each round doubles it. The
result is the pair of the propagate sharing and the generate sharing. -/
def ksLoopM (base : ℕ) (z o : WireId) :
    ℕ → ℕ → List WireId → List WireId →
      BuildM (wordSignature k) inputCount (List WireId × List WireId)
  | 0, _, ps, gs => pure (ps, gs)
  | m + 1, d, ps, gs => do
      let gs' ← ksGenM base d ps gs
      let ps' ← ksPropM base z o d ps
      ksLoopM base z o m (2 * d) ps' gs'

/-- The Kogge–Stone secure addition of two lists of Boolean shares runs `max R 1` rounds.
The wire `z` has the value zero. The program makes one constant gate for the word with all bits
one. For `1 ≤ R` the result is the sum if `k ≤ 2 ^ R + 1`. -/
def ksAddM (base : ℕ) (z : WireId) (R : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let o ← Word.const (BitVec.allOnes k)
  let ps ← xorSharesM xs ys
  let gs ← iswMulM base xs ys
  let pg ← ksLoopM base z o (R - 1) 1 ps gs
  let gs' ← ksGenM base (2 ^ (R - 1)) pg.1 pg.2
  let cs ← shlSharesByM 1 gs'
  xorSharesM ps cs

/-- The Kogge–Stone secure addition with `ksRounds k` rounds. -/
def ksSecAddM (base : ℕ) (z : WireId) (xs ys : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  ksAddM base z (ksRounds k) xs ys

/-- Add the arithmetic shares in the first list to the Boolean sharing in the second list, with the
Kogge–Stone secure addition. -/
def ksAddAllM (base : ℕ) (z : WireId) (n : ℕ) :
    List WireId → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [], acc => pure acc
  | a :: rest, acc => do
      let ys ← reshareM base z n a
      let acc ← ksSecAddM base z acc ys
      ksAddAllM base z n rest acc

/-- The conversion from arithmetic shares to Boolean shares as a program, with the Kogge–Stone
secure addition. An empty list gives an empty list. -/
def ksA2BM (base : ℕ) (z : WireId) :
    List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [] => pure []
  | a :: rest => do
      let acc ← reshareM base z (rest.length + 1) a
      ksAddAllM base z (rest.length + 1) rest acc

end Program

/-! ### The costs -/

/-- Random words for `max R 1` rounds. There are `3 * R - 1` ISW products
when `1 ≤ R` and two products when `R = 0`. -/
def ksAddRand (n R : ℕ) : ℕ :=
  n * (n - 1) / 2 + (R - 1) * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2

/-- Gate count for `max R 1` rounds. The count includes the all-ones gate
and excludes the supplied zero wire. -/
def ksAddGates (n R : ℕ) : ℕ :=
  1 + n + iswGates n + (R - 1) * (3 * iswGates n + 3 * n) + (iswGates n + 2 * n) + n + n

/-- The number of AND gates of the Kogge–Stone secure addition with `max R 1` rounds. -/
def ksAddAnds (n R : ℕ) : ℕ :=
  n * n + (R - 1) * (3 * (n * n)) + n * n

/-- The number of random values of the conversion with the Kogge–Stone secure addition. -/
def ksCgvRand (n k : ℕ) : ℕ := (n - 1) + (n - 1) * ((n - 1) + ksAddRand n (ksRounds k))

/-- The gate count of the conversion with the Kogge–Stone secure addition, without the gate for the
constant zero. -/
def ksCgvGates (n k : ℕ) : ℕ :=
  2 * (n - 1) + (n - 1) * (2 * (n - 1) + ksAddGates n (ksRounds k))

/-! ### The circuits -/

/-- The program of the Kogge–Stone secure addition with `max R 1` rounds. -/
def ksAddBody (n k R : ℕ) :
    BuildM (wordSignature k) (2 * n + ksAddRand n R) (List (List WireId)) := do
  let z ← Word.const 0
  let cs ← ksAddM (randId 2 n 0) z R (shareIds n 0) (shareIds n 1)
  pure [cs]

/-- The Kogge–Stone secure addition of two Boolean sharings with `n` shares on `k`-bit words, with
`max R 1` rounds. For `1 ≤ R` it computes the sum if `k ≤ 2 ^ R + 1`. -/
def ksAdd (n k R : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (ksAddRand n R) (ksAddBody n k R)

/-- The Kogge–Stone secure addition of two Boolean sharings with `n` shares on `k`-bit words. The
number of rounds is `ksRounds k`. -/
def ksSecAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  ksAdd n k (ksRounds k)

/-- The program of the conversion with the Kogge–Stone secure addition. -/
def ksCgvA2BBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + ksCgvRand n k) (List (List WireId)) := do
  let z ← Word.const 0
  let cs ← ksA2BM (randId 1 n 0) z (shareIds n 0)
  pure [cs]

/-- The conversion from arithmetic masking to Boolean masking with `n` shares on `k`-bit words:
the structure of `cgvA2B` with the Kogge–Stone secure addition. -/
def ksCgvA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (ksCgvRand n k) (ksCgvA2BBody n k)

end Masking.PINIConv
