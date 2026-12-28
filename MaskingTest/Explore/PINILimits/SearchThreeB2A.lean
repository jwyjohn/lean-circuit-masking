/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
# The exhaustive search for two-share 1-PINI B2A circuits, `k = 3`, four gates

A check by compiled evaluation. The `#eval` fails on an unexpected result. A search result is not
a proof. The search space is in `MaskingTest.Explore.PINILimits.Search`.

Result: with three random words, no two-share 1-PINI Boolean to arithmetic circuit for `k = 3` has
four or fewer gates. A solution with four gates needs at most three random words (an argument on
paper in the report of this direction). Thus the least number of gates for `k = 3` is five or more.

The run needs approximately six minutes.
-/

namespace MaskingTest.PINISearch

#eval expect .b2a 3 3 4 none

end MaskingTest.PINISearch
