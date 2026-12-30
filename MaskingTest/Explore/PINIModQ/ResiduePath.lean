/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ResiduePath

namespace Masking.PINIModQ

example (hk : 2 * 3 ≤ 2 ^ 3) :
    IsPINI (residueDecryptPair 2 3 3) 1 := by
  exact residueDecryptPair_isPINI 2 3 3 1 hk

example : Fintype.card (ResidueDecryptPairTape 2 3 3) =
    (2 ^ 3) ^ (2 * (a2bQ 2 3 3).randCount + (addQ 2 3 3).randCount +
      (decodeQ 2 3 3).randCount) * 3 ^ (secB2A 2 3 3).randCount := by
  exact residueDecryptPair_tapeCard 2 3 3

end Masking.PINIModQ
