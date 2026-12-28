/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.RandomProbing.Data

/-!
# The maximal and minimal sets for `goubinSNI 3`

This file has a result of evaluation. It is not a proof. For three bits, `goubinSNI` has 32 maximal
sets that are not failure sets, and 49 minimal failure sets. The evaluation needs approximately 5
seconds.

The slow check for four bits is in `MaskingTest.RandomProbing.SlowSNIFour`.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

#guard
  let T := wordTable (goubinSNI 3)
  let safe := safeSets T (secretCondition T decXor) T.all
  (maximalSets safe).length = 32 && (minimalFailureSets T safe).length = 49

end MaskingTest.RandomProbing
