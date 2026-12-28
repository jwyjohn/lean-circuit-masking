/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 3`

Checks by compiled evaluation, not proofs. Each `#eval` fails when the result is not the
expected one. The run time is approximately eleven minutes (measured: 145 s, 47 s, 415 s, 17 s
and 1 s).

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 0`: no secure A2B with at most `5` gates.
* `m = 1`: no secure A2B with at most `4` gates.
* `m = 2`: no secure A2B with at most `4` gates.
* `m = 3`: no secure A2B with at most `3` gates.
* With `m = 3 = 2 · 2 - 1` random words and at most `2` gates: none. Thus no secure A2B with at
  most `2` gates exists for any number of random words (the same argument on paper as for
  `k = 2`). The theorem `Masking.two_le_a2bGateComplexity` proves the bound `2` in the kernel.
-/

namespace MaskingTest.A2BSearch

#eval expect 3 0 5 none

#eval expect 3 1 4 none

#eval expect 3 2 4 none

#eval expect 3 3 3 none

#eval expect 3 3 2 none

end MaskingTest.A2BSearch
