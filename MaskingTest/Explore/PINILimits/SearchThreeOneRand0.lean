/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
# Two-share 1-PINI B2A circuits with one random word, `k = 3`, five gates, part 0 of 4

A check by compiled evaluation. The `#eval` fails on an unexpected result. A search result is not
a proof. The search space is in `MaskingTest.Explore.PINILimits.Search`.

The four parts together test existence through five gates with one random word.
The paper coverage argument uses equivalence classes of wire functions.
For `k = 3` the search finds no two-share 1-PINI Boolean to arithmetic solution. The
circuit `Masking.oneWordB2A` has seven gates and one random word. The evaluation and the
paper argument give a lower bound of six gates. The search says nothing about circuits with two
or more random words and five gates.

Part `j` generates the last stored level from the parents with index `j` modulo four.
-/

namespace MaskingTest.PINISearch

#eval expect .b2a 3 1 5 none 4 0

end MaskingTest.PINISearch
