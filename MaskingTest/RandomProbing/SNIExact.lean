/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.RandomProbing.GoubinSNIExact

/-!
# Checks of the failure function of `goubinSNI`

* The first part has the axioms of the main theorems of `Masking.RandomProbing.GoubinSNIExact`. The
  audit examines only the modules that `Masking.lean` imports.
* The second part has examples at the leakage probability `1 / 100`. The examples are proofs.

`MaskingTest.RandomProbing.DataThree` compares the evaluator with the coefficients for three bits.
-/

namespace MaskingTest.RandomProbing

open Masking

/-! ### Axioms -/

/-- info: 'Masking.GoubinExact.sniFails_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.GoubinExact.sniFails_iff

/-- info: 'Masking.goubinSNI_failureFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinSNI_failureFn_eq

/-- info: 'Masking.goubinB2A_failureFn_le_goubinSNI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinB2A_failureFn_le_goubinSNI

/-- info: 'Masking.goubinB2A_failureFn_lt_goubinSNI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinB2A_failureFn_lt_goubinSNI

/-- info: 'Masking.goubinB2A_failureFn_lt_goubinSNI_of_not_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinB2A_failureFn_lt_goubinSNI_of_not_out

/-- info: 'Masking.goubinSNI_failureCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinSNI_failureCoeff

/-- info: 'Masking.goubinSNI_failureFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinSNI_failureFn

/-- info: 'Masking.goubinSNI_isRPC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Masking.goubinSNI_isRPC

/-! ### Examples at the leakage probability `1 / 100` -/

/-- The failure function of `goubinSNI` is approximately `0.00159`. The example proves that it is at
most `0.0016`. -/
example (k : Nat) (hk : 3 ≤ k) :
    IsRandomProbingSecure ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (goubinSNI k).wires (1 / 100 : ℚ) (16 / 10000) := by
  unfold IsRandomProbingSecure
  rw [goubinSNI_failureFn hk]
  norm_num

/-- The bound `0.0015` of `goubinB2A` is not correct for `goubinSNI`. -/
example (k : Nat) (hk : 3 ≤ k) :
    ¬ IsRandomProbingSecure ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (goubinSNI k).wires (1 / 100 : ℚ) (15 / 10000) := by
  unfold IsRandomProbingSecure
  rw [goubinSNI_failureFn hk]
  norm_num

/-- With `t = 1`, the composability bound of `goubinSNI` for its 13 wires is at most `0.123`. -/
example (k : Nat) :
    IsRPC ((goubinSNI k).toGadget (wordInterp k)) (goubinSNI k).wires 1 (1 / 100 : ℚ)
      (123 / 1000) := by
  refine (goubinSNI_isRPC k (goubinSNI k).wires (by norm_num) (by norm_num)).mono ?_
  rw [goubinSNI_card_wires]
  norm_num

end MaskingTest.RandomProbing
