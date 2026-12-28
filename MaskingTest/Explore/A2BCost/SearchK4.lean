/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 4`, with random words

Checks by compiled evaluation, not proofs. Each `#eval` fails when the result is not the
expected one. The run time is approximately three minutes.

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 1`: no secure A2B with at most `4` gates.
* `m = 2`: no secure A2B with at most `3` gates.
* With `m = 3` random words and at most `2` gates: none. Thus no secure A2B with at most `2`
  gates exists for any number of random words (the argument on paper of
  `MaskingTest.Explore.A2BCost.SearchK2`).

The search without random words is in `MaskingTest.Explore.A2BCost.SearchK4NoRand`.
-/

namespace MaskingTest.A2BSearch

#eval expect 4 1 4 none

#eval expect 4 2 3 none

#eval expect 4 3 2 none

end MaskingTest.A2BSearch
