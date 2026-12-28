/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.HighOrderB2A

/-!
# The high-order conversion of Coron (CHES 2017): the program

The function `C n` has `n` Boolean shares as input and `n` arithmetic shares as output.

* For `n = 2`, `C 2` is the variant of Goubin's conversion with a refresh (`Masking.goubinSNI`).
* For `n ≥ 3`:
  1. Refresh `x₁, …, x_n, 0`. The last share collects the random values. The result is
     `a₁, …, a_{n+1}`.
  2. Let `z₁ = Ψ(a₁, a₂)` for an odd `n` and `z₁ = a₁ ⊕ Ψ(a₁, a₂)` for an even `n`.
     Let `z_i = Ψ(a₁, a_{i+1})` for `2 ≤ i ≤ n`.
  3. In each of the two branches `a₂, …, a_{n+1}` and `z₁, …, z_n`: refresh the `n` shares,
     replace the last two shares by their XOR, and call `C (n - 1)`.
  4. Group the two results `A` and `B`: `D_i = A_i + B_i` for `i ≤ n - 2`, `D_{n-1} = A_{n-1}`,
     and `D_n = B_{n-1}`.

## Main definitions

* `Masking.coronCM`: the function `C n` as a program.
* `Masking.coronB2A n k`: the conversion circuit for `n` shares on `k`-bit words.
* `Masking.coronGates`: the gate count of `Masking.coronCM` in the gate basis of this library.
* `Masking.coronSelect`: the difference between the operation count `Masking.coronOps` and the
  gates and random values of `Masking.coronCM`.

## Implementation notes

The algorithm is the function `convba` of the program CheckMasks of Coron. Section 3.2 of the
paper of Bettale, Coron and Zeitoun describes the same sequence of steps.
The paper of Coron has no case `n = 1`. Here `C 1` returns its input. This agrees with
`coronOps 1 = 0` and `coronRand 1 = 0`.

One constant gate at the start of the circuit gives the zero share of all the calls.

## References

* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
* J.-S. Coron, *CheckMasks*, <https://github.com/coron/checkmasks>, file `check_convba.lisp`.
* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to
  Arithmetic Masking*, TCHES 2018, Section 3.2.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

section Program

variable {k inputCount : ℕ}

/-- The variant of Goubin's conversion with a refresh, on two given wires.
The program `goubinSNIBody` applies the same sequence of gates to its input shares. -/
def goubinSNIM (base : ℕ) (x₁ x₂ : WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let s ← freshRand base
  let a₁ ← Word.xor x₁ s
  let a₂ ← Word.xor x₂ s
  let r ← freshRand base
  let w ← Word.xor r a₂
  let p ← Word.psi a₁ w
  let u ← Word.xor a₁ p
  let q ← Word.psi a₁ r
  let A₁ ← Word.xor u q
  pure [A₁, a₂]

/-- Replace the last two shares by their XOR. The list must have at least two entries. For a shorter
list the two indices are not different, and the result has no meaning. -/
def compressM (ys : List WireId) : BuildM (wordSignature k) inputCount (List WireId) := do
  let a ← getWire ys (ys.length - 2)
  let b ← getWire ys (ys.length - 1)
  let c ← Word.xor a b
  pure (ys.take (ys.length - 2) ++ [c])

/-- The shares of `Ψ(a, y₁ ⊕ … ⊕ y_n)`. For an even `n`, the first share has the term `a`.
The list `ys` must not be empty. -/
def psiSharesM (a : WireId) (ys : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let ps ← ys.mapM fun y => Word.psi a y
  let p ← getWire ps 0
  let z ← if ys.length % 2 = 0 then Word.xor a p else pure p
  pure (z :: ps.drop 1)

/-- The additive grouping of two lists with the same length. All elements but the last ones
are added in pairs. The two last elements stay. The two lists must not be empty. -/
def groupM (as bs : List WireId) : BuildM (wordSignature k) inputCount (List WireId) := do
  let sums ← (as.dropLast.zip bs.dropLast).mapM fun p => Word.add p.1 p.2
  let a ← getWire as (as.length - 1)
  let b ← getWire bs (bs.length - 1)
  pure (sums ++ [a, b])

/-- The function `C n` of Coron as a program.
The list `xs` has the `n` input wires. The wire `z` has the value zero.
The result has the `n` output wires. -/
def coronCM (base : ℕ) (z : WireId) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, _ => pure []
  | 1, xs => pure xs
  | 2, xs => do
      let x₁ ← getWire xs 0
      let x₂ ← getWire xs 1
      goubinSNIM base x₁ x₂
  | n + 3, xs => do
      let ys ← refreshLastM base (xs ++ [z])
      let y₁ ← getWire ys 0
      let rest := ys.drop 1
      let zs ← psiSharesM y₁ rest
      let us ← refreshLastM base rest
      let us ← compressM us
      let as ← coronCM base z (n + 2) us
      let vs ← refreshLastM base zs
      let vs ← compressM vs
      let bs ← coronCM base z (n + 2) vs
      groupM as bs

end Program

/-- The gate count of `coronCM` in the gate basis of this library. -/
def coronGates : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 9
  | n + 3 => 2 * coronGates (n + 2) + 9 * (n + 3) - 4 + (if (n + 3) % 2 = 0 then 1 else 0)

/-- The difference between the operation count `coronOps` and the gates and random values of
`coronCM`. For `n ≥ 3`, one level of the recursion adds two operations for an even `n` and three
operations for an odd `n`.

The interpretation of this difference is a derivation of this project. It is not a statement of a
paper: the difference agrees with a count of five operations for the first share `z₁`, two for `Ψ`
and three for a selection with the parity of `n`. The circuit knows the parity. Thus it needs one
XOR gate for an even `n` and no gate for an odd `n`. -/
def coronSelect : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => 2 * coronSelect (n + 2) + (if (n + 3) % 2 = 0 then 2 else 3)

/-- The program of the conversion for `n` shares. -/
def coronB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + coronRand n) (List (List WireId)) := do
  let z ← Word.const 0
  let ds ← coronCM (randId 1 n 0) z n (shareIds n 0)
  pure [ds]

/-- The conversion circuit of Coron for `n` shares on `k`-bit words. -/
def coronB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (coronRand n) (coronB2ABody n k)

end Masking
