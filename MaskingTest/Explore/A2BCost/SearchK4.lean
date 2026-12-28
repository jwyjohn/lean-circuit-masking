/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 4`, with random words

Checks by compiled evaluation. Each `#eval` fails on an unexpected result.

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 1`: no secure A2B with at most `4` gates.
* `m = 2`: no secure A2B with at most `3` gates.
* With `m = 3` random words there is no match through two gates.

The four modules named `SearchK4NoRand*` cover the search without random words.
-/

namespace MaskingTest.A2BSearch

#eval expect 4 1 4 none

#eval expect 4 2 3 none

#eval expect 4 3 2 none

end MaskingTest.A2BSearch
