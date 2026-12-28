/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 2`

Checks by compiled evaluation. Each `#eval` fails on an unexpected result.

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 2` random words: the least number of gates is `4`.
* `m = 5` random words give no secure A2B through three gates. The B3 report gives the
  argument on paper extending this exclusion to every randomness budget.
* `m = 0`: the least number of gates without random words is `6`.
-/

namespace MaskingTest.A2BSearch

#eval expect 2 2 4 (some 4)

#eval expect 2 5 3 none

#eval expect 2 0 6 (some 6)

end MaskingTest.A2BSearch
