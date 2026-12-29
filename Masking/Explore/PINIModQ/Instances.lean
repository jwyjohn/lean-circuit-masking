/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Privacy
public import Masking.Explore.PINIModQ.ConversionCosts

/-!
# Word widths for two concrete moduli

The parameter theorems keep the share count and the PINI order arbitrary.
Probing uses the uniform Boolean and canonical arithmetic input laws.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

/-- The addition and conversion properties at a given width and modulus. -/
structure Guarantees (k q : ℕ) [NeZero q] : Prop where
  /-- Both residue operands fit with one bit for the sign test. -/
  fits : 2 * q ≤ 2 ^ k
  /-- Every addition input is present and every output selects a wire. -/
  addLayout : ∀ n, (addQ n k q).WellFormed ∧ (addQ n k q).Complete
  /-- The Boolean sum has the canonical value for each pair of residues. -/
  addCorrect : ∀ (n : ℕ) (x : Fin 2 → Words n k) (ρ : Words (addQ n k q).randCount k)
    (i : Fin 1), ResidueOperands q x →
    (xorSum (((addQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q
  /-- The addition has SNI at full order. -/
  addSNI : ∀ n, IsSNI ((addQ n k q).toGadget (wordInterp k)) (n - 1)
  /-- The addition has PINI at every order. -/
  addPINI : ∀ n t, IsPINI ((addQ n k q).toGadget (wordInterp k)) t
  /-- The addition protects uniform Boolean sharings. -/
  addProbing : ∀ n, IsProbingSecure ((addQ (n + 1) k q).toGadget (wordInterp k))
    (xorEncoding (n + 1) k) n
  /-- Every conversion input is present and every output selects a wire. -/
  conversionLayout : ∀ n, (a2bQ n k q).WellFormed ∧ (a2bQ n k q).Complete
  /-- Each tuple of residues gives the same word under the two decoders. -/
  conversionCorrect : ∀ (n : ℕ) (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k)
    (i : Fin 1), ResidueShares q (x 0) →
    (xorEncoding n k).decode (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i) =
      (residueEncoding n k q).decode (x 0)
  /-- The conversion has SNI at full order. -/
  conversionSNI : ∀ n, IsSNI ((a2bQ n k q).toGadget (wordInterp k)) (n - 1)
  /-- The conversion has PINI at every order. -/
  conversionPINI : ∀ n t, IsPINI ((a2bQ n k q).toGadget (wordInterp k)) t
  /-- The conversion protects uniform canonical arithmetic sharings. -/
  conversionProbing : ∀ n, IsResidueProbingSecure q (a2bQ (n + 1) k q) n

/-- All guarantees follow from positivity and the width bound. -/
theorem guarantees (k q : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) : Guarantees k q where
  fits := hk
  addLayout n := ⟨addQ_wellFormed n k q, addQ_complete n k q⟩
  addCorrect n := addQ_correct n k q (NeZero.pos q) hk
  addSNI n := addQ_isSNI n k q
  addPINI n := addQ_isPINI n k q
  addProbing n := addQ_isProbingSecure n k q
  conversionLayout n := ⟨a2bQ_wellFormed n k q, a2bQ_complete n k q⟩
  conversionCorrect n := a2bQ_correct n k q (NeZero.pos q) hk
  conversionSNI n := a2bQ_isSNI n k q
  conversionPINI n := a2bQ_isPINI n k q
  conversionProbing n := a2bQ_isProbingSecure n k q (by omega)

/-- Thirteen bits suffice for the modulus 3329. -/
theorem q3329 : Guarantees 13 3329 := guarantees 13 3329 (by decide)

/-- Twenty-four bits suffice for the modulus 8380417. -/
theorem q8380417 : Guarantees 24 8380417 := guarantees 24 8380417 (by decide)

end Masking.PINIModQ
