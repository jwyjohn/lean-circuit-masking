/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# Width four without random words, part zero

The search divides the sets of level three by their index modulo four before it generates
level four. This evaluation covers residue zero. Together with `SearchK4NoRand1`,
`SearchK4NoRand2` and `SearchK4NoRand3` it covers the search through five gates.
-/

namespace MaskingTest.A2BSearch

#eval expect 4 0 5 none 4 0

end MaskingTest.A2BSearch
