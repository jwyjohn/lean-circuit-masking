/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin
public import Masking.Gadgets.Linear
public import Masking.Complexity.Asymptotics
public import Masking.Complexity.Recurrence

/-!
# High-order conversion from Boolean masking to arithmetic masking

Coron (CHES 2017) and Bettale, Coron, Zeitoun (TCHES 2018) gave conversion algorithms for each
number of shares `n`. The algorithms are recursive: each call does two calls with one share
less. Thus the cost is of the order `2 ^ n`. The cost does not depend on the word size `k`.

## The algorithm of Bettale, Coron and Zeitoun

The function `C n` has `n + 1` Boolean shares as input and `n` arithmetic shares as output.

* `C 1 (x₁, x₂) = x₁ ⊕ x₂`.
* For `n ≥ 2`: refresh the input to get `y₁, …, y_{n+1}` (the first share collects the random
  values). Let `z₁ = Ψ(y₁, y₂)` for an odd `n` and `z₁ = y₁ ⊕ Ψ(y₁, y₂)` for an even `n`.
  Let `z_i = Ψ(y₁, y_{i+1})` for `2 ≤ i ≤ n`. Let `A = C (n-1) (y₂, …, y_{n+1})` and
  `B = C (n-1) (z₁, …, z_n)`. The result is `D_i = A_i + B_i` for `i ≤ n - 2`,
  `D_{n-1} = A_{n-1}` and `D_n = B_{n-1}`.

The conversion of `n` shares calls `C n (x₁, …, x_n, 0)`.

## Main definitions

* `Masking.bczOps`, `Masking.bczRand`: the cost recurrences of Bettale, Coron and Zeitoun.
* `Masking.coronOps`, `Masking.coronRand`: the cost recurrences of Coron.
* `Masking.bczCM`: the function `C n` as a program.
* `Masking.bczB2A n k`: the conversion circuit for `n` shares on `k`-bit words.
* `Masking.bczGates`: the gate count of `Masking.bczCM` in the gate basis of this library.

## Implementation notes

The papers count elementary operations in their own cost model.
The gate count of the circuit in this library is `bczGates`. It is at most `bczOps`.

## References

* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to
  Arithmetic Masking*, TCHES 2018.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Cost recurrences of the papers -/

/-- The number of operations of `C n` in Bettale, Coron and Zeitoun:
`T 1 = 1` and `T n = 2 * T (n - 1) + 6 * n + 1`. -/
def bczOps : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * bczOps (n + 1) + 6 * (n + 2) + 1

/-- The number of random values of `C n` in Bettale, Coron and Zeitoun:
`R 1 = 0` and `R n = 2 * R (n - 1) + n`. -/
def bczRand : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 2 * bczRand (n + 1) + (n + 2)

/-- The number of operations in Coron: `T 2 = 11` and `T n = 2 * T (n - 1) + 12 * n - 3`. -/
def coronOps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 11
  | n + 3 => 2 * coronOps (n + 2) + 12 * (n + 3) - 3

/-- The number of random values in Coron: `R 2 = 2` and `R n = 2 * R (n - 1) + 3 * n - 2`. -/
def coronRand : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | n + 3 => 2 * coronRand (n + 2) + 3 * (n + 3) - 2

/-- The closed form `T n = 10 * 2 ^ n - 6 * n - 13`. -/
theorem bczOps_closed (n : ℕ) (hn : 1 ≤ n) : bczOps n + 6 * n + 13 = 10 * 2 ^ n := by
  sorry

/-- The closed form `R n = 3 * 2 ^ (n - 1) - n - 2`. -/
theorem bczRand_closed (n : ℕ) (hn : 1 ≤ n) : bczRand n + n + 2 = 3 * 2 ^ (n - 1) := by
  sorry

/-- The closed form `T n = 14 * 2 ^ n - 12 * n - 21`. -/
theorem coronOps_closed (n : ℕ) (hn : 2 ≤ n) : coronOps n + 12 * n + 21 = 14 * 2 ^ n := by
  sorry

/-- The closed form `R n = 3 * 2 ^ n - 3 * n - 4`. -/
theorem coronRand_closed (n : ℕ) (hn : 2 ≤ n) : coronRand n + 3 * n + 4 = 3 * 2 ^ n := by
  sorry

/-- The improved algorithm has a smaller number of operations for three or more shares.
For two shares, the algorithm of Coron has 11 operations and the improved algorithm has 15. -/
theorem bczOps_le_coronOps (n : ℕ) (hn : 3 ≤ n) : bczOps n ≤ coronOps n := by
  sorry

/-- The improved algorithm has a smaller number of random values. -/
theorem bczRand_le_coronRand (n : ℕ) (hn : 2 ≤ n) : bczRand n ≤ coronRand n := by
  sorry

theorem bczOps_isTheta : IsThetaAtTop bczOps fun n => 2 ^ n := by
  sorry

theorem bczRand_isTheta : IsThetaAtTop bczRand fun n => 2 ^ n := by
  sorry

theorem coronOps_isTheta : IsThetaAtTop coronOps fun n => 2 ^ n := by
  sorry

/-- The cost of the conversion has no polynomial bound in the number of shares. -/
theorem not_isPolyBounded_bczOps : ¬ IsPolyBounded bczOps := by
  sorry

/-! ### The function `C n` as a program -/

section Program

variable {k inputCount : ℕ}

/-- The function `C n` of Bettale, Coron and Zeitoun as a program.
The list `xs` has the `n + 1` input wires. The result has the `n` output wires. -/
def bczCM (base : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, _ => pure []
  | 1, xs => do
      let x₁ ← getWire xs 0
      let x₂ ← getWire xs 1
      let d ← Word.xor x₁ x₂
      pure [d]
  | n + 2, xs => do
      let ys ← refreshFirstM base xs
      let y₁ ← getWire ys 0
      let rest := ys.drop 1
      let psis ← rest.mapM fun y => Word.psi y₁ y
      let p₁ ← getWire psis 0
      let z₁ ← if (n + 2) % 2 = 0 then Word.xor y₁ p₁ else pure p₁
      let zs := z₁ :: psis.drop 1
      let as ← bczCM base (n + 1) rest
      let bs ← bczCM base (n + 1) zs
      let sums ← ((as.take n).zip (bs.take n)).mapM fun p => Word.add p.1 p.2
      let aLast ← getWire as n
      let bLast ← getWire bs n
      pure (sums ++ [aLast, bLast])

end Program

/-- The gate count of `bczCM` in the gate basis of this library. -/
def bczGates : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * bczGates (n + 1) + 5 * (n + 2) - 2 + (if (n + 2) % 2 = 0 then 1 else 0)

/-- The program of the conversion for `n` shares: `C n (x₁, …, x_n, 0)`. -/
def bczB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + bczRand n) (List (List WireId)) := do
  let z ← Word.const 0
  let ds ← bczCM (randId 1 n 0) n (shareIds n 0 ++ [z])
  pure [ds]

/-- The conversion circuit of Bettale, Coron and Zeitoun for `n` shares on `k`-bit words. -/
def bczB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (bczRand n) (bczB2ABody n k)

theorem bczB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (bczRand n) (bczB2ABody n k) = true := by
  sorry

/-- The gate count of the circuit: the gates of `C n` and one constant gate. -/
theorem bczB2A_size (n k : ℕ) : (bczB2A n k).size = bczGates n + 1 := by
  sorry

/-- The number of random values is the number in the paper. -/
theorem bczB2A_randCount (n k : ℕ) : (bczB2A n k).randCount = bczRand n := rfl

/-- The gate count of this library is at most the number of operations in the paper. -/
theorem bczGates_le_bczOps (n : ℕ) : bczGates n ≤ bczOps n := by
  sorry

theorem two_pow_le_bczGates (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ bczGates n := by
  sorry

/-- The gate count is of the order `2 ^ n`. -/
theorem bczGates_isTheta : IsThetaAtTop bczGates fun n => 2 ^ n := by
  sorry

/-- The gate count does not depend on the word size. -/
theorem bczB2A_size_kIndependent : KIndependent fun n k => (bczB2A n k).size := by
  sorry

/-- The number of random values does not depend on the word size. -/
theorem bczB2A_randCount_kIndependent : KIndependent fun n k => (bczB2A n k).randCount := by
  sorry

/-- Correctness: the conversion keeps the secret (Bettale, Coron, Zeitoun, Theorem 1). -/
theorem bczB2A_implements (n k : ℕ) (hn : 1 ≤ n) :
    Implements ((bczB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := by
  sorry

/-- The conversion is `(n - 1)`-SNI (Bettale, Coron, Zeitoun, Theorem 2). -/
theorem bczB2A_isSNI (n k : ℕ) (hn : 1 ≤ n) :
    IsSNI ((bczB2A n k).toGadget (wordInterp k)) (n - 1) := by
  sorry

end Masking
