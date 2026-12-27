/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the circuits

Each check examines a circuit of `Masking.Gadgets` for small parameters:
the build flag, the gate count, the number of random values, and the outputs.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### Build flags and costs -/

#guard (List.range 8).all fun k =>
  MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2ABody k) && (goubinB2A k).size == 7 &&
    (goubinB2A k).xorNonlinearCount == 2

#guard (fromTo 1 8).all fun k =>
  MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BBody k) && (goubinA2B k).size == 5 * k + 5

#guard (List.range 8).all fun k =>
  MaskedCircuit.buildOk 1 2 2 1 2 (goubinSNIBody k) && (goubinSNI k).size == 9

#guard (List.range 7).all fun n =>
  MaskedCircuit.buildOk 2 n n 1 0 (xorGadgetBody n 4) && (xorGadget n 4).size == n

#guard (List.range 7).all fun n =>
  MaskedCircuit.buildOk 2 n n 1 0 (addGadgetBody n 4) && (addGadget n 4).size == n

#guard (List.range 7).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (n - 1) (refreshMasksBody n 4) &&
    (refreshMasks n 4).size == 2 * (n - 1)

#guard (List.range 7).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n 4) &&
    (fullRefresh n 4).size == n * (n - 1)

#guard (List.range 7).all fun n =>
  MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (iswMulBody n 4) &&
    (iswMul n 4).size + 2 * n == 3 * n * n && (iswMul n 4).xorNonlinearCount == n * n

#guard MaskedCircuit.buildOk 2 2 2 1 1 domAndBody && domAnd.size == 8 && domAnd.andCount == 4

#guard (List.range 8).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (bczRand n) (bczB2ABody n 4) &&
    (bczB2A n 4).size == bczGates n + 1

/-! ### Cost recurrences -/

#guard (fromTo 1 12).all fun n => bczOps n + 6 * n + 13 == 10 * 2 ^ n
#guard (fromTo 1 12).all fun n => bczRand n + n + 2 == 3 * 2 ^ (n - 1)
#guard (fromTo 2 12).all fun n => coronOps n + 12 * n + 21 == 14 * 2 ^ n
#guard (fromTo 2 12).all fun n => coronRand n + 3 * n + 4 == 3 * 2 ^ n
#guard (List.range 12).all fun n => bczGates n ≤ bczOps n
#guard (fromTo 3 12).all fun n => bczOps n ≤ coronOps n
#guard bczOps 2 = 15 ∧ coronOps 2 = 11
#guard (fromTo 2 12).all fun n => bczRand n ≤ coronRand n
#guard (fromTo 1 12).all fun n => 2 ^ (n - 1) ≤ bczGates n

/-! ### Outputs on pseudo-random inputs -/

#guard (List.range 9).all fun k => check1 (goubinB2A k) xorL addL 60
#guard (List.range 9).all fun k => check1 (goubinA2B k) addL xorL 60
#guard (List.range 9).all fun k => check1 (goubinSNI k) xorL addL 60
#guard (List.range 6).all fun n => check1 (refreshMasks n 5) xorL xorL 40
#guard (List.range 6).all fun n => check1 (fullRefresh n 5) xorL xorL 40
#guard (List.range 6).all fun n => check2 (xorGadget n 5) xorL (· ^^^ ·) 40
#guard (List.range 6).all fun n => check2 (addGadget n 5) addL (· + ·) 40
#guard (List.range 6).all fun n => check2 (iswMul n 5) xorL (· &&& ·) 40
#guard (fromTo 1 7).all fun n => check1 (bczB2A n 5) xorL addL 25
#guard (fromTo 1 6).all fun n => check1 (bczB2A n 1) xorL addL 25
#guard (fromTo 1 6).all fun n => check1 (bczB2A n 8) xorL addL 25

/-! ### The functions of Goubin's conversions -/

#guard decide (∀ x r g : BitVec 3, goubinB2AFn x r g = (x ^^^ r) - r)
#guard decide (∀ a r g : BitVec 4, goubinA2BFn a r g = (a + r) ^^^ r)
#guard decide (∀ a r : BitVec 4, a + r = a ^^^ r ^^^ goubinU a r 3)
-- The number of steps `k - 1` is necessary: two steps are not sufficient for four bits.
#guard !decide (∀ a r : BitVec 4, a + r = a ^^^ r ^^^ goubinU a r 2)
#guard decide (∀ x a b : BitVec 4, goubinPhi x (a ^^^ b) = x ^^^ goubinPhi x a ^^^ goubinPhi x b)
#guard decide (IsXorAffine fun r : BitVec 4 => (5 ^^^ r) + r)
#guard !decide (IsXorAffine fun r : BitVec 3 => r + 1)
#guard decide (IsXorAffine fun r : BitVec 2 => r + 1)

end MaskingTest
