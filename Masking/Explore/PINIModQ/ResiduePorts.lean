/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResidueTape

/-!
# Residue ports for Boolean to arithmetic conversion

The circuit ports carry independent values of `Fin q`. The existing modular circuit uses
`ZMod q` ports, so the two tapes are related by `ZMod.finEquiv`. The wire and output layout stay
unchanged. This keeps the existing simulation and composition theorems available.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

/-- The tape of independent residue ports for the modular conversion. -/
abbrev ResiduePortTape (n k q : ℕ) := Fin (secB2A n k q).randCount → Fin q

/-- The canonical equivalence from a residue port to `ZMod q`. -/
noncomputable def residueFinEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q :=
  (ZMod.finEquiv q).toEquiv

/-- The componentwise equivalence between residue tapes and the modular tape. -/
noncomputable def residueTapeEquiv (n k q : ℕ) [NeZero q] :
    ResiduePortTape n k q ≃ ResidueTape n k q :=
  Equiv.piCongrRight (fun _ => residueFinEquiv q)

/-- Boolean to arithmetic conversion with independent residue ports. -/
noncomputable def residueB2AQ (n k q : ℕ) [NeZero q] :
    Gadget (Fin 1) (Fin 1) n n (BitVec k) (ResiduePortTape n k q) (ResidueWire n k q) where
  wire w x r := (residueB2A n k q).wire w x ((residueTapeEquiv n k q) r)
  out := (residueB2A n k q).out

/-- The residue-port gadget is a reindexing of the modular residue-tape gadget. -/
theorem residueB2AQ_refines (n k q : ℕ) [NeZero q] :
    (residueB2AQ n k q).Refines (residueB2A n k q) (residueTapeEquiv n k q) := by
  refine ⟨fun w => ⟨w, fun x r => rfl⟩, ?_⟩
  intro i j x r
  rfl

/-- Every residue tape gives canonical arithmetic shares for a canonical Boolean input. -/
theorem residueB2AQ_converts (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (hw : q ≤ 2 ^ k) :
    Converts q (residueB2AQ n k q) := by
  intro x r
  change ResidueShares q ((residueB2A n k q).output x ((residueTapeEquiv n k q) r) 0) ∧ _
  simpa [residueB2AQ] using residueB2A_converts n k q hk hw x
    ((residueTapeEquiv n k q) r)

/-- The residue-port conversion is SNI at the full order. -/
theorem residueB2AQ_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI (residueB2AQ n k q) (n - 1) :=
  (residueB2AQ_refines n k q).isSNI (residueB2A_isSNI n k q hk)

/-- The residue-port conversion is PINI at every order. -/
theorem residueB2AQ_isPINI (n k q t : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsPINI (residueB2AQ n k q) t :=
  (residueB2AQ_isSNI n k q hk).isPINI_each_order t

/-- Uniform Boolean sharings have probing security through the residue ports. -/
theorem residueB2AQ_isProbingSecure (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsProbingSecure (residueB2AQ (n + 1) k q) (xorEncoding (n + 1) k) n :=
  (residueB2AQ_isSNI (n + 1) k q hk).isProbingSecure (xorEncoding_isPrivate n k)

/-- A fixed canonical input has the uniform law on canonical output sharings. -/
theorem residueB2AQ_uniform (n k q : ℕ) [NeZero q] (hn : 0 < n)
    (hk : 1 ≤ k) (hw : q ≤ 2 ^ k) (x : Fin 1 → Words n k) :
    CanonicalOutput (residueB2AQ n k q) x ((xorSum (x 0)).toNat : ZMod q) := by
  exact (residueB2AQ_converts n k q hk hw).uniform hn hw (residueB2AQ_isSNI n k q hk) x

/-- The modular gate and residue-port counts of the conversion. -/
theorem residueB2AQ_cost (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    (secB2A n k q).size + 2 * n = k * (ModQ.bitGates n + 2 * n) ∧
      (secB2A n k q).randCount = k * (n * (n - 1)) := by
  exact ⟨secB2A_size n k q hk, secB2A_randCount n k q⟩

/-- The conversion has one residue port for each bit and unordered share pair. -/
theorem residueB2AQ_residuePortCount (n k q : ℕ) :
    (secB2A n k q).randCount = k * (n * (n - 1)) :=
  secB2A_randCount n k q

/-- The independent residue tape has one factor of `Fin q` per residue port. -/
theorem residueB2AQ_tapeCard (n k q : ℕ) [NeZero q] :
    Fintype.card (ResiduePortTape n k q) = q ^ (k * (n * (n - 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin, residueB2AQ_residuePortCount]
  simp

end Masking.PINIModQ
