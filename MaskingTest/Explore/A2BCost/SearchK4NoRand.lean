/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# The exhaustive search for `k = 4` without random words

Checks by compiled evaluation, not proofs. Each `#eval` fails when the result is not the
expected one. The search is split into four parts: the parents of level `4` are split by their
index modulo `4`. The union of the four parts is the exhaustive search. One run without parts
needed 18 minutes; each part needs less than ten minutes.

Result: for `k = 4` and `m = 0` no secure A2B with at most `5` gates.
-/

namespace MaskingTest.A2BSearch

#eval expect 4 0 5 none 4 0

#eval expect 4 0 5 none 4 1

#eval expect 4 0 5 none 4 2

#eval expect 4 0 5 none 4 3

end MaskingTest.A2BSearch
