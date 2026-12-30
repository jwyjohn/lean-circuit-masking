/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ResidueRegistered

namespace Masking.PINIModQ

example : (residueB2AQ_registeredCore 2 1 3).regCount =
    (residueB2AQ_registeredCore 2 1 3).size := by
  exact residueB2AQ_registeredCore_regCount 2 1 3

example : (residueB2AQ_registeredCore 2 1 3).randCount = 2 := by
  simpa using residueB2AQ_registeredCore_portCount 2 1 3

example : residueB2AQ_registeredRegisterCount 2 1 3 =
    (secB2A 2 1 3).size := by
  exact residueB2AQ_registeredRegisterCount_eq 2 1 3

end Masking.PINIModQ
