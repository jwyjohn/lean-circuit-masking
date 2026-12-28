/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Evaluator

/-!
# Checks of the random probing definitions and of the evaluator

A `#guard` is a check by evaluation. It is not a proof. An `example` is a proof.

* The first part compares the evaluator with the decision procedures of the library on small
  gadgets: for the secret, for the threshold, and for composability.
* The second part examines decoders with different numbers of sharings, and thresholds that are
  not smaller than the number of shares.
* The third part compares the evaluator with the list of coefficients that Belaïd, Coron, Prouff,
  Rivain, and Taleb (CRYPTO 2020, Section 3.1) give for the ISW multiplication with two shares.
* The fourth part has the literal list `goubinB2ACoeffs`. Two guards compare the evaluator with
  this list, for three and four bits. One example proves that the list is correct, for each word
  size `k ≥ 3`. One example proves an upper bound for the failure function at `1 / 100`. The
  examples do not use the evaluator.
* The fifth part has two guards for `Masking.IsRPCFailure`.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

/-! ### The decision procedures of the library

The left side uses the definitions of the library. The right side uses the evaluator. -/

/-- The coefficients `c 0, …, c bound` from the definitions of the library, for the secret and
for an encoding. -/
def libraryCoeffsFor {k m n o : Nat}
    (c : MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n o) (enc : Encoding n (BitVec k))
    (bound : Nat) : List Nat :=
  (List.range (bound + 1)).map fun i =>
    failureCoeff (IsFailureSet (c.toGadget (wordInterp k)) enc) c.wires i

/-- The coefficients `c 0, …, c bound` from the definitions of the library, for the XOR of the
shares. -/
def libraryCoeffs {k m n o : Nat} (c : MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n o)
    (bound : Nat) : List Nat :=
  libraryCoeffsFor c (xorEncoding n k) bound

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

/-- The coefficients `c 0, …, c 3` for composability with `t = 1`, from the definitions of the
library. The set `J` has the output shares that the simulator must also give. -/
def libraryComposabilityCoeffs (J : Finset (Fin 2)) : List Nat :=
  (List.range 4).map fun i =>
    failureCoeff (IsRPCFailure ((refreshMasks 2 1).toGadget (wordInterp 1)) 1 fun _ => J)
      (refreshMasks 2 1).wires i

/-- The same coefficients from the evaluator. The list `fixed` has the wires of the output
shares. -/
def evaluatorComposabilityCoeffs (fixed : List Nat) : List Nat :=
  let T := wordTable (refreshMasks 2 1)
  coeffs T (shareCondition T 1) T.all fixed 3

-- All twelve coefficients of the refresh gadget in the table for composability.
#guard (wordTable (refreshMasks 2 1)).outs = #[3, 4]
#guard libraryComposabilityCoeffs ∅ = evaluatorComposabilityCoeffs []
#guard libraryComposabilityCoeffs {0} = evaluatorComposabilityCoeffs [3]
#guard libraryComposabilityCoeffs {1} = evaluatorComposabilityCoeffs [4]
#guard evaluatorComposabilityCoeffs [] = [0, 0, 2, 8]
#guard evaluatorComposabilityCoeffs [3] = [0, 1, 6, 9]
#guard evaluatorComposabilityCoeffs [4] = [0, 1, 6, 9]

/-! ### Different numbers of sharings, and large thresholds -/

/-- The secret is the bitwise AND of two shares. For one bit, the secret `0` has three sharings,
and the secret `1` has one sharing. -/
def andEncoding (k : Nat) : Encoding 2 (BitVec k) := ⟨fun x => x 0 &&& x 1⟩

-- The coefficient `c 0` is zero: the empty observation does not depend on the secret.
#guard
  let T := wordTable (refreshMasks 2 1)
  coeffs T (secretCondition T fun l => l.foldl (· &&& ·) 1) T.all [] 5 = [0, 2, 10, 10, 5, 1]
#guard libraryCoeffsFor (refreshMasks 2 1) (andEncoding 1) 5 = [0, 2, 10, 10, 5, 1]

-- The decoder with only one secret: the secret `1` has no sharing. It gives no constraint.
#guard
  let T := wordTable (refreshMasks 2 1)
  coeffs T (secretCondition T fun _ => 0) T.all [] 5 = [0, 0, 0, 0, 0, 0]
#guard libraryCoeffsFor (refreshMasks 2 1) ⟨fun _ => 0⟩ 5 = [0, 0, 0, 0, 0, 0]

-- All shares are sufficient for a simulation. Thus no set fails for a threshold that is equal to
-- the number of shares, or larger.
#guard
  let T := wordTable (refreshMasks 2 1)
  coeffs T (shareCondition T 2) T.all [] 5 = [0, 0, 0, 0, 0, 0]
#guard
  let T := wordTable (refreshMasks 2 1)
  coeffs T (shareCondition T 3) T.all [] 5 = [0, 0, 0, 0, 0, 0]

/-- For a threshold that is not smaller than the number of shares, all coefficients are zero. -/
example (t : Nat) (ht : 2 ≤ t) (i : Nat) :
    failureCoeff (IsThresholdFailure ((refreshMasks 2 1).toGadget (wordInterp 1)) t)
      (refreshMasks 2 1).wires i = 0 :=
  (failureCoeff_eq_zero_iff _ _ _).mpr fun _ _ _ h =>
    h (fun _ => Finset.univ) (fun _ => by simpa using ht) (simulatable_univ _)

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

/-! ### Goubin's Boolean to arithmetic conversion -/

/-- The failure coefficients for each word size `k ≥ 3`, as a literal list. -/
def goubinB2ACoeffs : List Nat := [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1]

-- The evaluator gives the literal list for three and four bits.
#guard evaluatorCoeffs (goubinB2A 3) 10 = goubinB2ACoeffs
#guard evaluatorCoeffs (goubinB2A 4) 10 = goubinB2ACoeffs

/-- The literal list is correct, for each index and for each `k ≥ 3`. This is a proof. It does
not use the evaluator. -/
example (k : Nat) (hk : 3 ≤ k) (i : Nat) :
    failureCoeff (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinB2A k).wires i = goubinB2ACoeffs.getD i 0 :=
  goubinB2A_failureCoeff hk i

/-- An upper bound at the leakage probability `1 / 100`. This is a proof. The value of the
failure function is approximately `0.00148`. The example proves only that it is at most
`0.0015`. -/
example (k : Nat) (hk : 3 ≤ k) :
    IsRandomProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (goubinB2A k).wires (1 / 100 : ℚ) (15 / 10000) := by
  unfold IsRandomProbingSecure
  rw [goubinB2A_failureFn hk]
  norm_num

/-! ### Composability of Goubin's conversion without a leaking wire

For one bit, one input share is sufficient for the output share `0`. For two bits it is not
sufficient. `Masking.goubinB2A_isRPCFailure` proves the second fact for each `k ≥ 2`. -/

#guard !decide (IsRPCFailure ((goubinB2A 1).toGadget (wordInterp 1)) 1 (fun _ => {0}) ∅)
#guard decide (IsRPCFailure ((goubinB2A 2).toGadget (wordInterp 2)) 1 (fun _ => {0}) ∅)

end MaskingTest.RandomProbing
