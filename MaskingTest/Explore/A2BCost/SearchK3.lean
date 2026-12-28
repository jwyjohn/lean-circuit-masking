/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 3`

Checks by compiled evaluation. Each `#eval` fails on an unexpected result.

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 0`: no secure A2B with at most `5` gates.
* `m = 1`: no secure A2B with at most `4` gates.
* `m = 3` gives no secure A2B through two or three gates.

`SearchK3TwoRand` covers `m = 2`. The B3 report explains the reduction to a bounded
number of random words.
-/

namespace MaskingTest.A2BSearch

#eval expect 3 0 5 none

#eval expect 3 1 4 none

#eval expect 3 3 3 none

#eval expect 3 3 2 none

end MaskingTest.A2BSearch
