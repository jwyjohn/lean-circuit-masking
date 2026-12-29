/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
# The exhaustive search for two-share 1-PINI A2B circuits, `k = 3`, four gates

A check by compiled evaluation. The `#eval` fails on an unexpected result. A search result is not
a proof. The search space is in `MaskingTest.Explore.PINILimits.Search`.

Result: with three random words, no two-share 1-PINI arithmetic to Boolean circuit for `k = 3` has
four or fewer gates. The paper argument in the report gives a realization with
at most three random words for any such solution.

The run needs approximately six minutes.
-/

namespace MaskingTest.PINISearch

#eval expect .a2b 3 3 4 none

end MaskingTest.PINISearch
