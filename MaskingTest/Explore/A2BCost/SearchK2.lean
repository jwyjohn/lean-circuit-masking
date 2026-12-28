/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 2`

Checks by compiled evaluation, not proofs. Each `#eval` fails when the result is not the
expected one. The run time is approximately six minutes (measured: 32 s, 69 s and 242 s).

Results (search space: see `MaskingTest.Explore.A2BCost.Search`):

* `m = 2` random words: the least number of gates is `4`.
* `m = 5` random words: no secure A2B with at most `3` gates. A circuit with `g` gates uses at
  most `2 g - 1` random words (one argument is `A` or `r`), and the unused random words can be
  removed. Thus for `k = 2` no secure A2B with at most `3` gates exists, for any number of
  random words (an argument on paper for this step).
* `m = 0`: the least number of gates without random words is `6`.
-/

namespace MaskingTest.A2BSearch

#eval expect 2 2 4 (some 4)

#eval expect 2 5 3 none

#eval expect 2 0 6 (some 6)

end MaskingTest.A2BSearch
