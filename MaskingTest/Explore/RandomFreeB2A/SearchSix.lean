/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.RandomFreeB2A.Search

/-!
# The slow part of the search: 6 gates at the word level

The search space is the space of `MaskingTest.Explore.RandomFreeB2A.Search`: the word level with
`k = 2`, all gates of `wordSignature 2`, no random input, and only wires whose distribution does not
depend on the secret. The search finds a set of wire functions that 6 gates can give. With the two
shares exchanged, this set is the set of the wire functions of the circuit
`Masking.RandomFreeB2A.wordB2ATwo`.

The check compares two sets of truth tables. These sets do not have the operations, the arguments, or
the sequence of the gates. For example, `x + x` and `shl 1` of `x` give the same table. The program
`Masking.RandomFreeB2A.wordB2ATwoBody` gives the gates and the outputs of the circuit.

The check is an evaluation. The run time is approximately 25 to 45 seconds. The theorem
`Masking.RandomFreeB2A.wordB2ATwo_isRandomFree` is the proof that the circuit is correct and secure.
-/

namespace MaskingTest.RandomFreeB2A.Search

-- The search finds the set of the wire functions of `wordB2ATwo`, with the two shares exchanged.
#guard (wordSix.map fun ws => (ws.map swapTable).foldr insertSorted []) ==
  some (sixTables.foldr insertSorted [])

end MaskingTest.RandomFreeB2A.Search
