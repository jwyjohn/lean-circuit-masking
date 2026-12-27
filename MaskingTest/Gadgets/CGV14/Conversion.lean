/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import Masking.Gadgets.CGV14.Program

/-!
# Checks of the secure addition and of the conversion of Coron, Großschädl and Vadnala

These checks use compiled evaluation. They are not proofs.
-/

namespace MaskingTest.CGV14

open Masking Cslib.Circuits

/-! ### Build flags and costs -/

#guard (List.range 6).all fun n => [0, 1, 2, 5].all fun k =>
  MaskedCircuit.buildOk 2 n n 1 (secAddRand n k) (secAddBody n k)

#guard (List.range 6).all fun n => [0, 1, 2, 5].all fun k =>
  (secAdd n k).size == secAddGates n k + 1

#guard (List.range 5).all fun n => [0, 1, 2, 4].all fun k =>
  MaskedCircuit.buildOk 1 n n 1 (cgvA2BRand n k) (cgvA2BBody n k)

#guard (List.range 5).all fun n => [0, 1, 2, 4].all fun k =>
  (cgvA2B n k).size == cgvA2BGates n k + 1

-- The closed formulas for `1 ≤ k`.
#guard (List.range 9).all fun n => [1, 2, 8, 32].all fun k =>
  secAddGates n k == 3 * n ^ 2 * k && cgvA2BGates n k == (n - 1) * (2 * n + 3 * n ^ 2 * k)

-- The costs of the conversion for 32-bit words and 2, 3, 4, 5 shares.
#guard [2, 3, 4, 5].map (cgvA2BGates · 32) = [388, 1740, 4632, 9640]
#guard [2, 3, 4, 5].map (cgvA2BRand · 32) = [34, 198, 588, 1300]

/-! ### Correctness on pseudo-random inputs -/

#guard [1, 2, 3, 4].all fun n => [1, 2, 3, 8, 16].all fun k =>
  check2 (n := n) (secAdd n k) xorL (· + ·) 4

#guard [1, 2, 3, 4].all fun n => [1, 2, 3, 8].all fun k =>
  check1 (n := n) (cgvA2B n k) addL xorL 3

end MaskingTest.CGV14
