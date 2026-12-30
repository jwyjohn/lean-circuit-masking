/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResidueMinimum
public import Masking.Explore.PINIModQ.Decode

/-!
# A two-input residue decryption path

The path converts two arithmetic residue sharings to Boolean sharings, adds the Boolean
representatives modulo `q`, converts the result to canonical arithmetic shares with residue
ports, and applies the modular decoder. The two input conversions use independent tapes.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

/-- The two input positions of a parallel pair. -/
def pairInput : Fin 1 ⊕ Fin 1 → Fin 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The two outputs of a parallel pair as the inputs of a binary gadget. -/
def pairOutput : Fin 2 → Fin 1 ⊕ Fin 1 := fun i =>
  if i = 0 then .inl 0 else .inr 0

/-- Two independent arithmetic to Boolean conversions. -/
noncomputable abbrev pairA2BQ (n k q : ℕ) :=
  ((a2bQ n k q).toGadget (wordInterp k)).par
    ((a2bQ n k q).toGadget (wordInterp k)) |>.mapInputs pairInput

/-- The modular Boolean addition after the parallel conversions. -/
noncomputable abbrev pairAddQ (n k q : ℕ) :=
  ((addQ n k q).toGadget (wordInterp k)).mapInputs pairOutput

/-- The composed two-input decryption path. -/
def residueDecryptPair (n k q : ℕ) [NeZero q] :=
  let a := (pairAddQ n k q).comp (pairA2BQ n k q)
  let b := (residueB2AQ n k q).comp a
  ((decodeQ n k q).toGadget (wordInterp k)).comp b

/-- Canonical arithmetic inputs for the two-input path. -/
def PairResidueInputs (q : ℕ) (x : Fin 2 → Words n k) : Prop :=
  ResidueShares q (x 0) ∧ ResidueShares q (x 1)

/-- The residue path is PINI at every order. -/
theorem residueDecryptPair_isPINI (n k q t : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) :
    IsPINI (residueDecryptPair n k q) t := by
  classical
  apply IsPINI.comp
  · exact decodeQ_isPINI n k q t
  · apply IsPINI.comp
    · exact (residueB2AQ_isPINI n k q t (by omega))
    · apply IsPINI.comp
      · exact (addQ_isPINI n k q t).mapInputs pairOutput
      · exact ((a2bQ_isPINI n k q t).par (a2bQ_isPINI n k q t)).mapInputs pairInput

/-- The complete independent tape of the two-input path. -/
abbrev ResidueDecryptPairTape (n k q : ℕ) [NeZero q] :=
  ((((Fin (a2bQ n k q).randCount → BitVec k) ×
      (Fin (a2bQ n k q).randCount → BitVec k)) ×
      (Fin (addQ n k q).randCount → BitVec k)) ×
      ResiduePortTape n k q) ×
      (Fin (decodeQ n k q).randCount → BitVec k)

/-- The two-input path has the sum of the four component tape cardinalities. -/
theorem residueDecryptPair_tapeCard (n k q : ℕ) [NeZero q] :
    Fintype.card (ResidueDecryptPairTape n k q) =
      (2 ^ k) ^ (2 * (a2bQ n k q).randCount + (addQ n k q).randCount +
        (secB2A n k q).randCount + (decodeQ n k q).randCount) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv]
  rw [residueB2AQ_tapeCard]
  ring

end Masking.PINIModQ
