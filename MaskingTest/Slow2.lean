/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Slow
import MaskingTest.RandomProbing.Checks
import MaskingTest.Explore.A2BCost.SearchK2
import MaskingTest.Explore.A2BCost.SearchK3
import MaskingTest.Explore.A2BCost.SearchK3TwoRand
import MaskingTest.Explore.A2BCost.SearchK4NoRand
import MaskingTest.Explore.A2BCost.SearchK4NoRand1
import MaskingTest.Explore.A2BCost.SearchK4NoRand2
import MaskingTest.Explore.A2BCost.SearchK4NoRand3
import MaskingTest.Explore.RandomFreeB2A.SearchThreeBits
import MaskingTest.Explore.RandomFreeB2A.SearchThreeSix
import MaskingTest.Explore.RandomFreeB2AAlt.Minimum
import MaskingTest.Explore.Refresh4.SearchFive
import MaskingTest.Tools.FastCheck.Slow
import MaskingTest.Review.X1.Trust

/-!
# Longer tests

`lake build MaskingTest.Slow2` builds this group separately from `MaskingTest`.
The evaluations cover refresh, multiplication, random probing and searches at width three.
The kernel checks the proofs of the minimum gate counts at width two.

* `MaskingTest.Explore.A2BCost` covers the longer searches at widths two and three
  and four parts of the width-four search without fresh words.
* `MaskingTest.Explore.Refresh4.SearchFive` searches a family of five-share refresh circuits.
* `MaskingTest.Tools.FastCheck.Slow` compares the fast and generic decisions on the slow cases.
* `MaskingTest.Review.X1.Trust` checks the audit selection. The audit and benchmark both
  define `main`, so the two test groups import them separately.
-/
