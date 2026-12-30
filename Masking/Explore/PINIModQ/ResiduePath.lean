/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResidueMinimum
public import Masking.Explore.PINIModQ.Decode
public import Masking.Explore.PINIModQ.Addition

/-!
# A two-input residue decryption path

The path converts two arithmetic residue sharings to Boolean sharings, adds the Boolean
representatives modulo `q`, converts the result to canonical arithmetic shares with residue
ports, and applies the modular decoder. The two input conversions use independent tapes.
-/

@[expose] public section

namespace Masking.PINIModQ

noncomputable section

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
noncomputable def residueDecryptPair (n k q : ℕ) [NeZero q] :=
  let a := (pairAddQ n k q).comp (pairA2BQ n k q)
  let b := (residueB2AQ n k q).comp a
  ((decodeQ n k q).toGadget (wordInterp k)).comp b

abbrev ResidueDecryptPairWire (n k q : ℕ) [NeZero q] :=
  ((((Option (Cslib.Circuits.Wire (a2bQ n k q).inputCount (a2bQ n k q).size) ⊕
      Option (Cslib.Circuits.Wire (a2bQ n k q).inputCount (a2bQ n k q).size)) ⊕
      Option (Cslib.Circuits.Wire (addQ n k q).inputCount (addQ n k q).size)) ⊕
      ResidueWire n k q) ⊕
      Option (Cslib.Circuits.Wire (decodeQ n k q).inputCount (decodeQ n k q).size))

instance residueDecryptPairA_deq (n k q : ℕ) :
    DecidableEq (Option (Cslib.Circuits.Wire (a2bQ n k q).inputCount
      (a2bQ n k q).size)) := by infer_instance

instance residueDecryptPairB_deq (n k q : ℕ) :
    DecidableEq (Option (Cslib.Circuits.Wire (addQ n k q).inputCount
      (addQ n k q).size)) := by infer_instance

instance residueDecryptPairC_deq (n k q : ℕ) :
    DecidableEq (Option (Cslib.Circuits.Wire (decodeQ n k q).inputCount
      (decodeQ n k q).size)) := by infer_instance

instance residueDecryptPairWireDecidableEq (n k q : ℕ) [NeZero q] :
    DecidableEq (ResidueDecryptPairWire n k q) := by infer_instance

/-- Canonical arithmetic inputs for the two-input path. -/
def PairResidueInputs {n k : ℕ} (q : ℕ) (x : Fin 2 → Words n k) : Prop :=
  ResidueShares q (x 0) ∧ ResidueShares q (x 1)

/-- The complete independent tape of the two-input path. -/
abbrev ResidueDecryptPairTape (n k q : ℕ) [NeZero q] :=
  ((((Fin (a2bQ n k q).randCount → BitVec k) ×
      (Fin (a2bQ n k q).randCount → BitVec k)) ×
      (Fin (addQ n k q).randCount → BitVec k)) ×
      ResiduePortTape n k q) ×
      (Fin (decodeQ n k q).randCount → BitVec k)

/-- The output of the path is the decoder output on the residue conversion output. -/
theorem residueDecryptPair_output (n k q : ℕ) [NeZero q]
    (x : Fin 2 → Words n k) (ρ : ResidueDecryptPairTape n k q) :
    (residueDecryptPair n k q).output x ρ 0 =
      ((decodeQ n k q).toGadget (wordInterp k)).output
        (fun _ => (residueB2AQ n k q).output
          ((pairAddQ n k q).output ((pairA2BQ n k q).output x ρ.1.1.1) ρ.1.1.2)
          ρ.1.2 0) ρ.2 0 := by
  simp only [residueDecryptPair, Gadget.output_comp]
  congr 2
  funext i
  fin_cases i
  rfl

set_option maxHeartbeats 1000000 in
/-- The residue path is PINI at every order. -/
theorem residueDecryptPair_isPINI (n k q t : ℕ) [NeZero q]
    (hk : 2 * q ≤ 2 ^ k) :
    IsPINI (residueDecryptPair n k q) t := by
  have hkpos : 1 ≤ k := by
    by_contra h
    have hz : k = 0 := by omega
    subst k
    simp at hk
    have hqpos := NeZero.pos q
    omega
  have hPair : IsPINI
      ((pairAddQ n k q).comp (pairA2BQ n k q)) t := by
    exact (addQ_isPINI n k q t).mapInputs pairOutput |>.comp
      (((a2bQ_isPINI n k q t).par (a2bQ_isPINI n k q t)).mapInputs pairInput)
  have hResidue : IsPINI
      ((residueB2AQ n k q).comp ((pairAddQ n k q).comp (pairA2BQ n k q))) t :=
    (residueB2AQ_isPINI n k q t hkpos).comp hPair
  simpa [residueDecryptPair] using (decodeQ_isPINI n k q t).comp hResidue

/-- The ordinary gate budget of the two-input path. -/
def residueDecryptPairGateBudget (n k q : ℕ) : ℕ :=
  2 * (a2bQ n k q).size + (addQ n k q).size +
    (secB2A n k q).size + (decodeQ n k q).size

/-- The word-port budget of the two-input path. -/
def residueDecryptPairWordPortBudget (n k q : ℕ) : ℕ :=
  2 * (a2bQ n k q).randCount + (addQ n k q).randCount +
    (decodeQ n k q).randCount

/-- The residue-port budget of the two-input path. -/
def residueDecryptPairResiduePortBudget (n k q : ℕ) : ℕ :=
  (secB2A n k q).randCount

/-- The path budgets are the sums of the component budgets. -/
theorem residueDecryptPair_budget (n k q : ℕ) :
    residueDecryptPairGateBudget n k q =
        2 * (a2bQ n k q).size + (addQ n k q).size +
          (secB2A n k q).size + (decodeQ n k q).size ∧
      residueDecryptPairWordPortBudget n k q =
        2 * (a2bQ n k q).randCount + (addQ n k q).randCount +
          (decodeQ n k q).randCount ∧
      residueDecryptPairResiduePortBudget n k q = (secB2A n k q).randCount := by
  constructor
  · rfl
  constructor <;> rfl

/-- The two-input path has the sum of the four component tape cardinalities. -/
theorem residueDecryptPair_tapeCard (n k q : ℕ) [NeZero q] :
    Fintype.card (ResidueDecryptPairTape n k q) =
      (2 ^ k) ^ (2 * (a2bQ n k q).randCount + (addQ n k q).randCount +
        (decodeQ n k q).randCount) * q ^ (secB2A n k q).randCount := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hword : Fintype.card (BitVec k) = 2 ^ k := by
    rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]
  rw [hword]
  calc
    _ = ((2 ^ k) ^ (a2bQ n k q).randCount *
        (2 ^ k) ^ (a2bQ n k q).randCount) *
        ((2 ^ k) ^ (addQ n k q).randCount *
          (2 ^ k) ^ (decodeQ n k q).randCount) *
        q ^ (secB2A n k q).randCount := by ring
    _ = (2 ^ k) ^ (2 * (a2bQ n k q).randCount) *
        (2 ^ k) ^ ((addQ n k q).randCount + (decodeQ n k q).randCount) *
        q ^ (secB2A n k q).randCount := by
      rw [← pow_add, ← pow_add]
      simp [two_mul]
    _ = (2 ^ k) ^ (2 * (a2bQ n k q).randCount +
        (addQ n k q).randCount + (decodeQ n k q).randCount) *
        q ^ (secB2A n k q).randCount := by
      rw [← pow_add]
      congr 2
      omega

end

end Masking.PINIModQ
