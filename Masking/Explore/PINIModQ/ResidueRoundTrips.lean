/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResiduePorts
public import Masking.Explore.PINIModQ.RoundTrips

/-!
# Round trips with residue ports

The forward arithmetic to Boolean conversions use word tapes. The reverse conversion can use
the independent residue tape directly. The existing round-trip proof only needs conversion,
full-order SNI, and the exact residue domain, so it transfers without a new security argument.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ PINIConv

/-- Both forward conversions compose with the residue-port B2A in both directions. -/
theorem residue_port_roundTrips (n k q : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) :
    let b := residueB2AQ n k q
    let a := (a2bQ n k q).toGadget (wordInterp k)
    let c := (recA2BQ n k q).toGadget (wordInterp k)
    RoundTrips q (a.comp b) (b.comp a) ∧ RoundTrips q (c.comp b) (b.comp c) := by
  have pos : 1 ≤ k := by
    have := NeZero.pos q
    by_contra! he
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  have hw : q ≤ 2 ^ k := by omega
  have hb := residueB2AQ_converts n k q pos hw
  have hs := residueB2AQ_isSNI n k q pos
  exact ⟨(a2bQ_forward n k q hk).roundTrips hw hb hs,
    (recA2BQ_forward n k q hk).roundTrips hw hb hs⟩

end Masking.PINIModQ
