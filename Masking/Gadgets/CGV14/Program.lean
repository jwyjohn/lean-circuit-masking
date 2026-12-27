/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult

/-!
# The secure addition and the conversion of Coron, Großschädl and Vadnala (CHES 2014)

## The secure addition

The inputs are `n` Boolean shares of `x` and `n` Boolean shares of `y`. The output is `n` Boolean
shares of `x + y`. This is Algorithm 2 (`SecAddGoubin`) on the slides of the authors. It works on
whole words. It uses the carry recursion of Goubin (`Masking.goubinU`) on shares:

1. `w = SecAnd(x, y)`, `u = 0`, `a = x ⊕ y`.
2. For `k - 1` times: `u = 2 (SecAnd(u, a) ⊕ w)`.
3. The result is `a ⊕ u`.

`SecAnd` is the multiplication of Ishai, Sahai and Wagner (`Masking.iswMulM`). The first step calls it
one time, and each step of the loop calls it one time. The slides compute `x ⊕ y ⊕ u` in the last
step. The program uses the wires of `a` again.

Algorithm 1 (`SecAdd`) on the slides computes the carry one bit at a time. The module
`Masking.Gadgets.CGV14.Ripple` has a circuit for it.

## The conversion from arithmetic masking to Boolean masking

The input is `n` arithmetic shares `A₁, …, A_n`. The algorithm shares each `A_i` into `n` random
Boolean shares. Then it adds the `n` sharings with `n - 1` secure additions.
The cost is of the order `n ^ 3 * k`.

The authors call this algorithm the simple solution. Their final algorithm has the cost
`O(n ^ 2 * k)`. It is recursive, and it uses a function `Expand` from `n / 2` shares to `n` shares.
The project had no source with the exact listing of `Expand`. Thus this library does not have the
recursive algorithm.

## Main definitions

* `Masking.secAdd n k`: the secure addition for `n` shares on `k`-bit words.
* `Masking.cgvA2B n k`: the conversion for `n` shares on `k`-bit words.

## Implementation notes

The sharing of `A_i` is a refresh of the shares `0, …, 0, A_i`. The slides of the authors do not
give the gates of this step.

One constant gate at the start of each circuit gives the value zero.

## References

* J.-S. Coron, J. Großschädl, P. K. Vadnala, *Secure Conversion between Boolean and Arithmetic
  Masking of Any Order*, CHES 2014. The source for this file is the slides of the authors.
* L. Goubin, *A Sound Method for Switching between Boolean and Arithmetic Masking*, CHES 2001.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

section Program

variable {k inputCount : ℕ}

/-- The share-wise XOR of two lists of wires. The two lists must have the same length. For different
lengths, `List.zip` removes the last entries of the longer list. -/
def xorSharesM (xs ys : List WireId) : BuildM (wordSignature k) inputCount (List WireId) :=
  (xs.zip ys).mapM fun p => Word.xor p.1 p.2

/-- Shift each share by one bit to the left. -/
def shlSharesM (xs : List WireId) : BuildM (wordSignature k) inputCount (List WireId) :=
  xs.mapM fun x => Word.shl x 1

/-- The loop of the secure addition. One step computes `u = 2 (SecAnd(u, a) ⊕ w)`. -/
def secCarryM (base : ℕ) (as ws : List WireId) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, us => pure us
  | m + 1, us => do
      let vs ← iswMulM base us as
      let vs ← xorSharesM vs ws
      let us ← shlSharesM vs
      secCarryM base as ws m us

/-- The secure addition of two lists of Boolean shares. The wire `z` has the value zero. -/
def secAddM (base : ℕ) (z : WireId) (xs ys : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let ws ← iswMulM base xs ys
  let as ← xorSharesM xs ys
  let us ← secCarryM base as ws (k - 1) (List.replicate xs.length z)
  xorSharesM as us

/-- Share the wire `a` into `n` Boolean shares, for `1 ≤ n`. This is a refresh of the shares
`0, …, 0, a`. For `n = 0` the result is the list `[a]`, because `0 - 1 = 0`. -/
def reshareM (base : ℕ) (z : WireId) (n : ℕ) (a : WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  refreshLastM base (List.replicate (n - 1) z ++ [a])

/-- Add the arithmetic shares in the first list to the Boolean sharing in the second list. -/
def addAllM (base : ℕ) (z : WireId) (n : ℕ) :
    List WireId → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [], acc => pure acc
  | a :: rest, acc => do
      let ys ← reshareM base z n a
      let acc ← secAddM base z acc ys
      addAllM base z n rest acc

/-- The conversion from arithmetic shares to Boolean shares as a program. The number of output shares
is the number of input shares. An empty list gives an empty list. -/
def cgvA2BM (base : ℕ) (z : WireId) :
    List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [] => pure []
  | a :: rest => do
      let acc ← reshareM base z (rest.length + 1) a
      addAllM base z (rest.length + 1) rest acc

end Program

/-- The gate count of the ISW multiplication. -/
def iswGates (n : ℕ) : ℕ := 4 * (n * (n - 1) / 2) + n * n

/-- The number of random values of the secure addition. -/
def secAddRand (n k : ℕ) : ℕ := n * (n - 1) / 2 + (k - 1) * (n * (n - 1) / 2)

/-- The gate count of the secure addition without the constant gate. -/
def secAddGates (n k : ℕ) : ℕ := iswGates n + n + (k - 1) * (iswGates n + 2 * n) + n

/-- The number of random values of the conversion. -/
def cgvA2BRand (n k : ℕ) : ℕ := (n - 1) + (n - 1) * ((n - 1) + secAddRand n k)

/-- The gate count of the conversion without the constant gate. -/
def cgvA2BGates (n k : ℕ) : ℕ := 2 * (n - 1) + (n - 1) * (2 * (n - 1) + secAddGates n k)

/-- The program of the secure addition. -/
def secAddBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + secAddRand n k) (List (List WireId)) := do
  let z ← Word.const 0
  let cs ← secAddM (randId 2 n 0) z (shareIds n 0) (shareIds n 1)
  pure [cs]

/-- The secure addition of two Boolean sharings with `n` shares on `k`-bit words. -/
def secAdd (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (secAddRand n k) (secAddBody n k)

/-- The program of the conversion from arithmetic masking to Boolean masking. -/
def cgvA2BBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + cgvA2BRand n k) (List (List WireId)) := do
  let z ← Word.const 0
  let cs ← cgvA2BM (randId 1 n 0) z (shareIds n 0)
  pure [cs]

/-- The conversion from arithmetic masking to Boolean masking with `n` shares on `k`-bit words. -/
def cgvA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (cgvA2BRand n k) (cgvA2BBody n k)

end Masking
