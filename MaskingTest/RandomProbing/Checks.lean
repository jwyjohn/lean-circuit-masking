/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Evaluator

/-!
# Checks of the random probing definitions and of the evaluator

This file has checks by evaluation. A check is not a proof.

* The first part compares the evaluator with the decision procedure of the library on small
  gadgets.
* The second part compares the evaluator with the list of coefficients that Belaïd, Coron, Prouff,
  Rivain, and Taleb (CRYPTO 2020, Section 3.1) give for the ISW multiplication with two shares.
* The third part compares the evaluator with the theorems `Masking.goubinB2A_failureCoeff` and
  `Masking.goubinB2A_failureFn`.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

/-! ### The decision procedure of the library

The left side uses the definitions of the library. The right side uses the evaluator. -/

/-- The coefficients `c 0, …, c bound` from the definitions of the library. -/
def libraryCoeffs {k m n o : Nat} [NeZero n]
    (c : MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n o) (bound : Nat) : List Nat :=
  (List.range (bound + 1)).map fun i =>
    failureCoeff (IsFailureSet (c.toGadget (wordInterp k)) (xorEncoding n k)) c.wires i

/-- The coefficients `c 0, …, c bound` from the evaluator, for all wires. -/
def evaluatorCoeffs {k m n o : Nat} (c : MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n o)
    (bound : Nat) : List Nat :=
  let T := wordTable c
  coeffs T (secretCondition T decXor) T.all [] bound

-- All coefficients of the refresh gadget with two shares.
#guard libraryCoeffs (refreshMasks 2 1) 5 = evaluatorCoeffs (refreshMasks 2 1) 5
#guard libraryCoeffs (refreshMasks 2 2) 5 = evaluatorCoeffs (refreshMasks 2 2) 5
-- All coefficients of Goubin's Boolean to arithmetic conversion for one bit.
#guard libraryCoeffs (goubinB2A 1) 10 = evaluatorCoeffs (goubinB2A 1) 10
-- The first coefficients for two bits.
#guard libraryCoeffs (goubinB2A 2) 3 = evaluatorCoeffs (goubinB2A 2) 3

/-! ### The published example

The circuit is the ISW multiplication with two shares as in the paper. The paper counts the copies
of a wire: each input share and each random value has several wires. Thus the list `isw2Leak` has
some wire numbers more than one time. The paper does not count the output wires. -/

/-- The body of the ISW multiplication with two shares. -/
def isw2Body : BuildM boolSignature (2 * 2 + 1) (List (List WireId)) := do
  let x₀ := shareId 2 0 0
  let x₁ := shareId 2 0 1
  let y₀ := shareId 2 1 0
  let y₁ := shareId 2 1 1
  let r ← freshRand (randId 2 2 0)
  let c₀ ← Bit.and x₀ y₀
  let z₀ ← Bit.xor c₀ r
  let c₁ ← Bit.and x₁ y₁
  let c₂ ← Bit.xor c₁ r
  let c₃ ← Bit.and x₀ y₁
  let c₄ ← Bit.xor c₂ c₃
  let c₅ ← Bit.and x₁ y₀
  let z₁ ← Bit.xor c₄ c₅
  pure [[z₀, z₁]]

/-- The ISW multiplication with two shares. -/
def isw2 : MaskedCircuit boolSignature (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 1 isw2Body

/-- The 21 wires of the paper: three wires for each input share and for the random value, and one
wire for each internal gate. -/
def isw2Leak : List Nat :=
  [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 7, 8, 9, 10, 11]

#guard MaskedCircuit.buildOk 2 2 2 1 1 isw2Body

#guard
  let T := bitTable isw2
  coeffs T (secretCondition T decXor) isw2Leak [] 21 =
    [0, 0, 51, 754, 4827, 18875, 52994, 115520, 203176, 293844, 352702, 352715, 293930, 203490,
      116280, 54264, 20349, 5985, 1330, 210, 21, 1]

/-! ### The theorems for Goubin's Boolean to arithmetic conversion -/

/-- The list of `Masking.goubinB2A_failureCoeff`. -/
def goubinB2ACoeffs : List Nat := [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1]

#guard evaluatorCoeffs (goubinB2A 3) 10 = goubinB2ACoeffs
#guard evaluatorCoeffs (goubinB2A 4) 10 = goubinB2ACoeffs

/-- The evaluator and the theorem agree, for each index. The theorem is for each `k ≥ 3`. -/
example (k : Nat) (hk : 3 ≤ k) (i : Nat) :
    failureCoeff (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinB2A k).wires i = goubinB2ACoeffs.getD i 0 :=
  goubinB2A_failureCoeff hk i

/-- A numerical example: for the leakage probability `1 / 100`, the failure probability is
approximately `0.00148`. -/
example (k : Nat) (hk : 3 ≤ k) :
    IsRandomProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (goubinB2A k).wires (1 / 100 : ℚ) (15 / 10000) := by
  unfold IsRandomProbingSecure
  rw [goubinB2A_failureFn hk]
  norm_num

end MaskingTest.RandomProbing
