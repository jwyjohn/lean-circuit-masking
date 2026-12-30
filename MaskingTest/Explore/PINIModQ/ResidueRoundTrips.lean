/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ResidueRoundTrips

namespace Masking.PINIModQ

example :
    let b := residueB2AQ 2 3 3
    let a := (a2bQ 2 3 3).toGadget (wordInterp 3)
    let c := (recA2BQ 2 3 3).toGadget (wordInterp 3)
    RoundTrips 3 (a.comp b) (b.comp a) ∧ RoundTrips 3 (c.comp b) (b.comp c) := by
  exact residue_port_roundTrips 2 3 3 (by decide)

end Masking.PINIModQ
