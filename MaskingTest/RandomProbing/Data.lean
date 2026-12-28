/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Evaluator

/-!
# Failure coefficients of conversion gadgets for one and two bits

This file has the data of the report `docs/directions/C4.md` for small word sizes. The data are
results of evaluation. They are not proofs. The data for three and more bits are in
`MaskingTest.RandomProbing.DataThree`.

The entry `i` of each list is the coefficient `c i`: the number of the failure sets with `i`
wires.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

/-- The coefficients `c 0, …, c bound` for all wires, with the output wires. -/
def allCoeffs (T : Table) (dec : List Nat → Nat) (bound : Nat := T.wires) : List Nat :=
  coeffs T (secretCondition T dec) T.all [] bound

/-- All coefficients for the wires that are not output wires. -/
def internalCoeffs (T : Table) (dec : List Nat → Nat) : List Nat :=
  coeffs T (secretCondition T dec) T.internal [] T.internal.length

/-- The coefficients `c 0, …, c 3` of random probing composability for `t = 1`. The first list is
for no output share. The next lists are for each output share. -/
def composabilityCoeffs (T : Table) : List (List Nat) :=
  let C := shareCondition T 1
  coeffs T C T.all [] 3 :: T.outs.toList.map fun o => coeffs T C T.all [o] 3

/-! ### All wires -/

-- Goubin, Boolean to arithmetic.
#guard allCoeffs (wordTable (goubinB2A 1)) decXor = [0, 0, 6, 52, 143, 211, 196, 118, 45, 10, 1]
#guard allCoeffs (wordTable (goubinB2A 2)) decXor = [0, 0, 11, 95, 202, 251, 210, 120, 45, 10, 1]
-- The strongly non-interfering variant of Goubin's conversion, Boolean to arithmetic.
#guard allCoeffs (wordTable (goubinSNI 1)) decXor =
  [0, 0, 7, 86, 401, 977, 1512, 1631, 1267, 713, 286, 78, 13, 1]
#guard allCoeffs (wordTable (goubinSNI 2)) decXor =
  [0, 0, 12, 146, 610, 1246, 1707, 1715, 1287, 715, 286, 78, 13, 1]
-- Goubin, arithmetic to Boolean.
#guard allCoeffs (wordTable (goubinA2B 1)) (decAdd 1) =
  [0, 0, 19, 166, 588, 1213, 1693, 1713, 1287, 715, 286, 78, 13, 1]
#guard allCoeffs (wordTable (goubinA2B 2)) (decAdd 2) =
  [0, 0, 75, 722, 2999, 8540, 18556, 31823, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816,
    153, 18, 1]
-- Bettale, Coron, and Zeitoun, Boolean to arithmetic, two shares. One of the 16 wires is the
-- output of the gate for the constant zero.
#guard allCoeffs (wordTable (bczB2A 2 1)) decXor =
  [0, 0, 9, 142, 878, 2964, 6518, 10275, 12200, 11164, 7931, 4355, 1819, 560, 120, 16, 1]
#guard allCoeffs (wordTable (bczB2A 2 2)) decXor =
  [0, 0, 16, 245, 1363, 4006, 7831, 11384, 12859, 11439, 8008, 4368, 1820, 560, 120, 16, 1]
-- Multiplications with two shares.
#guard allCoeffs (bitTable domAnd) decXor =
  [0, 0, 22, 210, 683, 1283, 1716, 1716, 1287, 715, 286, 78, 13, 1]
#guard allCoeffs (wordTable (iswMul 2 1)) decXor =
  [0, 0, 22, 210, 683, 1283, 1716, 1716, 1287, 715, 286, 78, 13, 1]
#guard allCoeffs (wordTable (iswMul 2 2)) decXor =
  [0, 0, 22, 210, 683, 1283, 1716, 1716, 1287, 715, 286, 78, 13, 1]
-- Refresh gadgets.
#guard allCoeffs (wordTable (refreshMasks 2 1)) decXor = [0, 0, 2, 8, 5, 1]
#guard allCoeffs (wordTable (refreshMasks 2 2)) decXor = [0, 0, 2, 8, 5, 1]
#guard allCoeffs (wordTable (refreshMasks 3 1)) decXor = [0, 0, 0, 3, 24, 67, 67, 34, 9, 1]
#guard allCoeffs (wordTable (refreshMasks 3 2)) decXor = [0, 0, 0, 3, 24, 67, 67, 34, 9, 1]
#guard allCoeffs (wordTable (refreshMasks 4 1)) decXor =
  [0, 0, 0, 0, 4, 48, 235, 581, 720, 532, 251, 75, 13, 1]
#guard allCoeffs (wordTable (fullRefresh 3 1)) decXor =
  [0, 0, 0, 4, 46, 217, 514, 620, 455, 216, 66, 12, 1]

/-! ### Two-wire failure sets

The distribution of the values on a failure set depends on the secret. The values do not always
give the secret. For example, `{0, 9}` is a failure set for two bits, but the values `(0, 0)` on
these wires occur for the secret `0` and for the secret `1`. -/

-- Goubin's Boolean to arithmetic conversion.
#guard
  let T := wordTable (goubinB2A 1)
  failureSets T (secretCondition T decXor) T.all 2 =
    [[0, 1], [1, 4], [1, 8], [1, 9], [2, 7], [3, 6]]
#guard
  let T := wordTable (goubinB2A 2)
  failureSets T (secretCondition T decXor) T.all 2 =
    [[0, 1], [0, 9], [1, 4], [1, 5], [1, 8], [1, 9], [2, 7], [3, 6], [4, 8], [5, 6], [5, 7]]

/-! ### Without the output wires -/

#guard internalCoeffs (wordTable (goubinB2A 1)) decXor = [0, 0, 2, 18, 41, 44, 26, 8, 1]
#guard internalCoeffs (wordTable (goubinB2A 2)) decXor = [0, 0, 5, 40, 64, 55, 28, 8, 1]
#guard internalCoeffs (wordTable (goubinSNI 1)) decXor =
  [0, 0, 3, 36, 157, 325, 395, 312, 163, 55, 11, 1]
#guard internalCoeffs (wordTable (goubinSNI 2)) decXor =
  [0, 0, 6, 68, 258, 429, 453, 329, 165, 55, 11, 1]
#guard internalCoeffs (wordTable (goubinA2B 1)) (decAdd 1) =
  [0, 0, 14, 98, 277, 442, 459, 330, 165, 55, 11, 1]
#guard internalCoeffs (wordTable (goubinA2B 2)) (decAdd 2) =
  [0, 0, 64, 498, 1778, 4346, 8001, 11439, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1]
#guard internalCoeffs (wordTable (bczB2A 2 1)) decXor =
  [0, 0, 5, 73, 412, 1228, 2298, 2973, 2792, 1937, 989, 363, 91, 14, 1]
#guard internalCoeffs (bitTable domAnd) decXor =
  [0, 0, 17, 119, 312, 460, 462, 330, 165, 55, 11, 1]
#guard internalCoeffs (wordTable (iswMul 2 1)) decXor =
  [0, 0, 17, 119, 312, 460, 462, 330, 165, 55, 11, 1]
#guard internalCoeffs (wordTable (refreshMasks 2 1)) decXor = [0, 0, 1, 1]
#guard internalCoeffs (wordTable (refreshMasks 3 1)) decXor = [0, 0, 0, 1, 4, 4, 1]

/-! ### Random probing composability for `t = 1` -/

#guard composabilityCoeffs (wordTable (goubinB2A 1)) =
  [[0, 0, 6, 52], [0, 1, 13, 60], [0, 4, 34, 112]]
-- The value `c 0 = 1`: the output share of the wire 9 is not a function of one input share.
-- `Masking.goubinB2A_isRPCFailure` proves this for each `k ≥ 2`.
#guard composabilityCoeffs (wordTable (goubinB2A 2)) =
  [[0, 1, 23, 104], [1, 10, 45, 120], [0, 5, 39, 118]]
#guard composabilityCoeffs (wordTable (goubinSNI 1)) =
  [[0, 0, 7, 86], [0, 1, 18, 121], [0, 4, 48, 239]]
#guard composabilityCoeffs (wordTable (goubinSNI 2)) =
  [[0, 0, 13, 158], [0, 3, 48, 249], [0, 5, 56, 261]]
#guard composabilityCoeffs (wordTable (bczB2A 2 1)) =
  [[0, 0, 9, 142], [0, 4, 64, 428], [0, 1, 24, 212]]
#guard composabilityCoeffs (wordTable (refreshMasks 2 1)) =
  [[0, 0, 2, 8], [0, 1, 6, 9], [0, 1, 6, 9]]
#guard composabilityCoeffs (wordTable (fullRefresh 2 1)) =
  [[0, 0, 2, 8], [0, 1, 6, 9], [0, 1, 6, 9]]
#guard composabilityCoeffs (wordTable (iswMul 2 1)) =
  [[0, 0, 22, 210], [0, 3, 54, 264], [0, 3, 54, 264]]

end MaskingTest.RandomProbing
