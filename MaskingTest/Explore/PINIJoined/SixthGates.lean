/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.SmallGates
import Masking.Explore.PINILimits.OneCount

namespace Masking.PINIJoined
open PINIConv PINILimits A2BCostAlt

#guard thirteen.size == 13 && strongThree.size == 15 && strongThree.randCount == 1
#guard (List.range 20).all fun k =>
  (shiftSeed k).size == 11 + 5*(k-2) && (shiftSeed k).randCount == 1 &&
  (goubinB2AOneRand k).size == 7

#eval (List.range 17).map fun k =>
  (k, (shiftSeed k).size, Reuse.gates k + 2, (goubinA2BOneRand k).size,
    shortUpper false k, shortUpper true k)

end Masking.PINIJoined
