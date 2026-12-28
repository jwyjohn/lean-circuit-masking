/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Data

/-!
# Slow check: the first coefficients of `goubinSNI 4`

This file needs approximately one minute. It has a result of evaluation. It is not a proof. The
theorem `Masking.goubinSNI_failureCoeff` gives all coefficients for each `k ≥ 3`. This file compares
the evaluator with the theorem for four bits and for the coefficients `c 0, …, c 3`.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

#guard allCoeffs (wordTable (goubinSNI 4)) decXor 3 = [0, 0, 16, 167]

end MaskingTest.RandomProbing
