/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.RandomFreeB2A.SearchThree

/-!
# The slow part of the search for `k = 3`: 6 gates at the word level

The search space is the word level of `MaskingTest.Explore.RandomFreeB2A.SearchThree`: words of 3
bits, all gates of `wordSignature 3`, no random input, and only wires whose distribution does not
depend on the secret.

The check calculates the 202853 sets with 4 gates. It keeps one set for each orbit of the exchange of
the two shares. For each of these 101702 sets, the function `lastTwo` examines each function of the
fifth gate and each solution that a sixth gate can give. This is a total of 7019566 pairs of a set and
a function of the fifth gate. There is no solution.

Thus each conversion for `k = 3` in this search space has 7 or more gates. The result is an
evaluation. It is not a proof. The run time is approximately 3 minutes.
-/

namespace MaskingTest.RandomFreeB2A.SearchThree

#guard
  let l := level 4
  let c := l.filter isCanonical
  l.size == 202853 && !l.any goal && c.size == 101702 && allLastTwo c == (7019566, [])

end MaskingTest.RandomFreeB2A.SearchThree
