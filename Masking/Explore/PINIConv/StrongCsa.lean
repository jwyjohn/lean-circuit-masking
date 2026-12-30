/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ErasedCsa
public import Masking.Explore.PINIMixed.CarryMaskBounds
public import Masking.Explore.PINIConv.Table

/-!
# Carry-save conversions after register erasure

Register erasure gives ordinary word circuits with PINI at every order.
A complete Boolean refresh after erasure gives SNI at the full order.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIMixed

/-! ### Boolean to arithmetic -/

/-- The carry-save B2A with all explicit registers replaced by aliases. -/
def erasedCsaB2A (n k : ℕ) : Rec.Circuit n k :=
  eraseRegisters (robustCsaB2A n k)

/-- The erased carry-save B2A has valid outputs and complete inputs. -/
theorem erasedCsaB2A_valid (n k : ℕ) :
    (erasedCsaB2A n k).WellFormed ∧ (erasedCsaB2A n k).Complete :=
  eraseRegisters_valid _ (robustCsaB2A_valid n k)

/-- The erased carry-save B2A computes the arithmetic sharing of a Boolean sum. -/
theorem erasedCsaB2A_implements (n k : ℕ) :
    Implements ((erasedCsaB2A n k).toGadget (wordInterp k))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) :=
  eraseRegisters_implements (robustCsaB2A_implements n k)

/-- Register erasure preserves PINI for the carry-save B2A. -/
theorem erasedCsaB2A_isPINI (n k t : ℕ) :
    IsPINI ((erasedCsaB2A n k).toGadget (wordInterp k)) t :=
  eraseRegisters_isPINI (robustCsaB2A_isRobustPINI n k t)

/-- The erased carry-save B2A protects a private Boolean input. -/
theorem erasedCsaB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((erasedCsaB2A (n+1) k).toGadget (wordInterp k))
      (xorEncoding (n+1) k) n :=
  (erasedCsaB2A_isPINI _ _ n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

/-- Register erasure removes exactly the explicit register gates from the B2A. -/
theorem erasedCsaB2A_cost (n k : ℕ) :
    (erasedCsaB2A n k).size = csaMaskGates n k - csaMaskRegs n k ∧
    (erasedCsaB2A n k).randCount = csaMaskWords n k := by
  obtain ⟨g,q,w,_⟩ := robustCsaB2A_cost n k
  obtain ⟨e,r⟩ := eraseRegisters_cost _ (robustCsaB2A_marks n k)
  rw [g,q] at e
  exact ⟨by unfold erasedCsaB2A; omega, r.trans w⟩

/-- The carry-save B2A followed by a complete refresh is one word circuit. -/
def strongCsaB2A (n k : ℕ) : Rec.Circuit n k :=
  refreshThen (erasedCsaB2A n k)

/-- The refreshed carry-save B2A has valid outputs and complete inputs. -/
theorem strongCsaB2A_valid (n k : ℕ) :
    (strongCsaB2A n k).WellFormed ∧ (strongCsaB2A n k).Complete :=
  ⟨seqCircuit_wellFormed (c₂ := erasedCsaB2A n k) (c₁ := fullRefresh n k)
      (fullRefresh_wellFormed n k) (erasedCsaB2A_valid n k).1,
    PINIJoined.seqCircuit_complete (c₂ := erasedCsaB2A n k) (c₁ := fullRefresh n k)
      (fullRefresh_wellFormed n k) (MaskedCircuit.complete_build _ _ _ _ _ _)⟩

/-- The refreshed carry-save B2A computes the same arithmetic sharing. -/
theorem strongCsaB2A_implements (n k : ℕ) :
    Implements ((strongCsaB2A n k).toGadget (wordInterp k))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) :=
  refreshThen_implements _ (erasedCsaB2A_implements n k)

/-- The refreshed carry-save B2A is SNI at the full order. -/
theorem strongCsaB2A_isSNI (n k : ℕ) :
    IsSNI ((strongCsaB2A n k).toGadget (wordInterp k)) (n - 1) :=
  refreshThen_isSNI _ (readsRands_of_complete (erasedCsaB2A_valid n k).2)
    (erasedCsaB2A_isPINI n k (n - 1)).isNI

/-- The refreshed carry-save B2A is PINI at every order. -/
theorem strongCsaB2A_isPINI (n k t : ℕ) :
    IsPINI ((strongCsaB2A n k).toGadget (wordInterp k)) t :=
  (strongCsaB2A_isSNI n k).isPINI_each_order t

/-- The refreshed carry-save B2A protects a private Boolean input. -/
theorem strongCsaB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((strongCsaB2A (n+1) k).toGadget (wordInterp k))
      (xorEncoding (n+1) k) n :=
  (strongCsaB2A_isSNI (n+1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- The refresh adds the exact gate and random word costs to the erased B2A. -/
theorem strongCsaB2A_cost (n k : ℕ) :
    (strongCsaB2A n k).size = (erasedCsaB2A n k).size + n * (n - 1) ∧
    (strongCsaB2A n k).randCount = (erasedCsaB2A n k).randCount + n * (n - 1) / 2 :=
  ⟨by rw [strongCsaB2A, refreshThen_size]; omega,
    by rw [strongCsaB2A, refreshThen_randCount]; omega⟩

/-! ### Arithmetic to Boolean -/

/-- The carry-save A2B after a complete Boolean output refresh. -/
def strongCsaA2B (n k : ℕ) : Rec.Circuit n k :=
  thenRefresh (erasedCsaA2B n k) (erasedCsaA2B_valid n k).1

/-- The refreshed carry-save A2B has valid outputs and complete inputs. -/
theorem strongCsaA2B_valid (n k : ℕ) :
    (strongCsaA2B n k).WellFormed ∧ (strongCsaA2B n k).Complete :=
  ⟨seqCircuit_wellFormed (c₂ := fullRefresh n k) (c₁ := erasedCsaA2B n k)
      (erasedCsaA2B_valid n k).1 (fullRefresh_wellFormed n k),
    PINIJoined.seqCircuit_complete (c₂ := fullRefresh n k) (c₁ := erasedCsaA2B n k)
      (erasedCsaA2B_valid n k).1 (erasedCsaA2B_valid n k).2⟩

/-- The refreshed carry-save A2B computes the Boolean sharing of an arithmetic sum. -/
theorem strongCsaA2B_implements (n k : ℕ) :
    Implements ((strongCsaA2B n k).toGadget (wordInterp k))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) :=
  thenRefresh_implements _ _ (erasedCsaA2B_implements n k)

/-- The refreshed carry-save A2B is SNI at the full order. -/
theorem strongCsaA2B_isSNI (n k : ℕ) :
    IsSNI ((strongCsaA2B n k).toGadget (wordInterp k)) (n - 1) :=
  thenRefresh_isSNI _ _ (erasedCsaA2B_isPINI n k (n - 1)).isNI

/-- The refreshed carry-save A2B is PINI at every order. -/
theorem strongCsaA2B_isPINI (n k t : ℕ) :
    IsPINI ((strongCsaA2B n k).toGadget (wordInterp k)) t :=
  (strongCsaA2B_isSNI n k).isPINI_each_order t

/-- The refreshed carry-save A2B protects a private arithmetic input. -/
theorem strongCsaA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((strongCsaA2B (n+1) k).toGadget (wordInterp k))
      (addEncoding (n+1) (BitVec k)) n :=
  (strongCsaA2B_isSNI (n+1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The refresh adds the exact gate and random word costs to the erased A2B. -/
theorem strongCsaA2B_cost (n k : ℕ) :
    (strongCsaA2B n k).size = (erasedCsaA2B n k).size + n * (n - 1) ∧
    (strongCsaA2B n k).randCount = (erasedCsaA2B n k).randCount + n * (n - 1) / 2 :=
  ⟨thenRefresh_size _ _, thenRefresh_randCount _ _⟩

end Masking.PINIConv
