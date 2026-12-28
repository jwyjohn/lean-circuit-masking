/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Data

/-!
# Failure coefficients of conversion gadgets for three and more bits

This file has the slower part of the data of the report `docs/directions/C4.md`. The data are
results of evaluation. They are not proofs. For the large tables, the file gives only the first
coefficients.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

-- Goubin, Boolean to arithmetic. `Masking.goubinB2A_failureCoeff` proves the list for each
-- `k ≥ 3`.
#guard allCoeffs (wordTable (goubinB2A 3)) decXor =
  [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1]
#guard
  let T := wordTable (goubinB2A 3)
  failureSets T (secretCondition T decXor) T.all 2 =
    [[0, 1], [0, 9], [1, 4], [1, 5], [1, 8], [1, 9], [2, 7], [3, 6], [4, 8], [4, 9], [5, 6],
      [5, 7], [5, 8], [5, 9], [8, 9]]
#guard internalCoeffs (wordTable (goubinB2A 3)) decXor = [0, 0, 6, 42, 64, 55, 28, 8, 1]

-- The strongly non-interfering variant of Goubin's conversion, Boolean to arithmetic.
-- `Masking.goubinSNI_failureCoeff` proves the list for each `k ≥ 3`.
#guard allCoeffs (wordTable (goubinSNI 3)) decXor =
  [0, 0, 16, 167, 639, 1252, 1707, 1715, 1287, 715, 286, 78, 13, 1]

-- Goubin, arithmetic to Boolean.
#guard allCoeffs (wordTable (goubinA2B 3)) (decAdd 3) =
  [0, 0, 161, 1687, 8797, 33621, 100939, 245156, 490314, 817190, 1144066, 1352078, 1352078,
    1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1]
#guard allCoeffs (wordTable (goubinA2B 4)) (decAdd 4) 2 = [0, 0, 267]

-- Bettale, Coron, and Zeitoun, Boolean to arithmetic, two shares.
#guard allCoeffs (wordTable (bczB2A 2 3)) decXor =
  [0, 0, 20, 272, 1427, 4065, 7851, 11386, 12859, 11439, 8008, 4368, 1820, 560, 120, 16, 1]

-- The ISW multiplication with two shares.
#guard allCoeffs (wordTable (iswMul 2 3)) decXor 3 = [0, 0, 22, 210]

end MaskingTest.RandomProbing
