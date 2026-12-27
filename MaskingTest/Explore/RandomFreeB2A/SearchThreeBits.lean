/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.RandomFreeB2A.SearchThree

/-!
# The slow part of the search for `k = 3`: 5 more gates at the bit level

The search space is the bit level of `MaskingTest.Explore.RandomFreeB2A.SearchThree`. The start has the
6 input bits and the 5 gates of `bitB2A 2`. The output bits at the positions 0 and 1 are the output
bits of `bitB2A 2`. The two output bits at the position 2 are free. The gates are all gates of
`boolSignature`. The distribution of each wire does not depend on the secret.

The check calculates the 128301 sets with 3 more gates. For each set, the function `Bits.lastTwo`
examines each function of the fourth gate and each solution that a fifth gate can give. This is a total
of 13360472 pairs of a set and a function of the fourth gate. There is no solution.

The circuit `bitB2A 3` has 6 more gates. Thus 6 is the smallest number for this start. The result is an
evaluation. It is not a proof. It is not a bound for circuits with a different start. The run time
is approximately 2 to 5 minutes.
-/

namespace MaskingTest.RandomFreeB2A.SearchThree

#guard
  let l := Bits.level 3
  l.size == 128301 && !l.any Bits.goal && Bits.allLastTwo l == (13360472, [])

end MaskingTest.RandomFreeB2A.SearchThree
