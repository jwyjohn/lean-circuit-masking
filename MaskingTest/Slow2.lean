/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Slow
import MaskingTest.RandomProbing.Checks
import MaskingTest.Explore.RandomFreeB2A.SearchThreeBits
import MaskingTest.Explore.RandomFreeB2A.SearchThreeSix
import MaskingTest.Explore.RandomFreeB2AAlt.Minimum

/-!
# Longer tests

`lake build MaskingTest.Slow2` builds this group separately from `MaskingTest`.
The evaluations cover refresh, multiplication, random probing and searches at width three.
The kernel checks the proofs of the minimum gate counts at width two.
-/
