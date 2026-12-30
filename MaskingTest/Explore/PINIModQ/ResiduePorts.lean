/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ResidueGadgets

namespace Masking.PINIModQ

example : Fintype.card (ResiduePortTape 2 1 3) = 9 := by
  simpa using residueB2AQ_tapeCard 2 1 3

example : Fintype.card (ResiduePortTape 2 2 3) = 81 := by
  simpa using residueB2AQ_tapeCard 2 2 3

example : Fintype.card (ResiduePortTape 2 1 5) = 25 := by
  simpa using residueB2AQ_tapeCard 2 1 5

example : Fintype.card (ResidueRefreshTape 3 3) = 27 := by
  simpa using refreshQ_tapeCard 3 3

#guard (Fintype.card (ResiduePortTape 2 1 3) == 9)
#guard (Fintype.card (ResiduePortTape 2 2 3) == 81)
#guard (Fintype.card (ResiduePortTape 2 1 5) == 25)

end Masking.PINIModQ
