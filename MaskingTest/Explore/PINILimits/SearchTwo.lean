/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
# The exhaustive search for two-share 1-PINI conversions, `k ≤ 2`

Checks by compiled evaluation. Each `#eval` fails on an unexpected result. A search result is not
a proof. The search space is in `MaskingTest.Explore.PINILimits.Search`.

Results:

* The engine agrees with pointwise evaluation on small parameters (`inputsAgree`,
  `localityAgrees`).
* `k = 1`: zero gates, both directions.
* `k = 2`, one random word: the least number of gates is 4, both directions. Each solution passes
  the decision procedures of the library (`Masking.fastIsPINI`).
* At width two with two random words the search finds no solution through three gates.
  The paper argument gives a realization with at most two words for any such solution.
  The kernel proves both width-two minima separately in `Masking.Explore.PINILimits.Four`.
-/

namespace MaskingTest.PINISearch

#guard inputsAgree .a2b 2 1
#guard inputsAgree .b2a 2 2
#guard inputsAgree .a2b 3 1
#guard localityAgrees .a2b 1 2
#guard localityAgrees .a2b 2 1
#guard localityAgrees .b2a 2 1
#guard localityAgrees .b2a 2 0
#guard localityAgrees .a2b 3 1

#eval expect .a2b 1 0 1 (some 0)

#eval expect .b2a 1 0 1 (some 0)

#eval expect .a2b 2 1 4 (some 4)

#eval expect .b2a 2 1 4 (some 4)

#eval expect .a2b 2 2 3 none

#eval expect .b2a 2 2 3 none

end MaskingTest.PINISearch
