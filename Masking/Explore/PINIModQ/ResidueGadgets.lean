/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResiduePorts
public import Masking.Gadgets.ModQ.Mult
public import Masking.Composition.RefreshMul
public import Masking.Composition.Correctness

/-!
# Refresh and multiplication with residue ports

The residue model uses one independent value of `Fin q` at every random port.
The arithmetic basis uses `ZMod q`. The componentwise equivalence below transfers
the existing correctness and security proofs without changing the wire layout.
-/

@[expose] public section

namespace Masking.PINIModQ

open Masking

/-- The residue tape of the modular refresh. -/
abbrev ResidueRefreshTape (n q : ℕ) := Fin (modRefresh n q).randCount → Fin q

/-- The residue tape of the modular multiplication matrix. -/
abbrev ResidueMulTape (n q : ℕ) := Fin (modMul n q).randCount → Fin q

/-- The wire type of the modular refresh. -/
abbrev ResidueRefreshWire (n q : ℕ) :=
  Option (Cslib.Circuits.Wire (modRefresh n q).inputCount (modRefresh n q).size)

/-- The equivalence between a refresh tape of residues and a `ZMod q` tape. -/
noncomputable def residueRefreshTapeEquiv (n q : ℕ) [NeZero q] :
    ResidueRefreshTape n q ≃ (Fin (modRefresh n q).randCount → ZMod q) :=
  show (Fin (modRefresh n q).randCount → Fin q) ≃
      (Fin (modRefresh n q).randCount → ZMod q)
  from Equiv.piCongrRight (fun _ : Fin (modRefresh n q).randCount => residueFinEquiv q)

/-- RefreshADD with independent uniform residue ports. -/
noncomputable def refreshQ (n q : ℕ) [NeZero q] :
    Gadget (Fin 1) (Fin 1) n n (ZMod q) (ResidueRefreshTape n q) (ResidueRefreshWire n q) where
  wire w x r :=
    ((modRefresh n q).toGadget (modInterp q)).wire w x ((residueRefreshTapeEquiv n q) r)
  out := (modRefresh n q).out

/-- The residue refresh is a tape reindexing of the modular refresh. -/
theorem refreshQ_refines (n q : ℕ) [NeZero q] :
    (refreshQ n q).Refines ((modRefresh n q).toGadget (modInterp q))
      (residueRefreshTapeEquiv n q) := by
  refine ⟨fun w => ⟨w, fun x r => rfl⟩, ?_⟩
  intro i j x r
  rfl

/-- The refresh preserves the additive secret. -/
theorem refreshQ_implements (n q : ℕ) [NeZero q] :
    Implements (refreshQ n q) (addEncoding n (ZMod q)) (addEncoding n (ZMod q)) (fun s => s) :=
  (refreshQ_refines n q).implements (modRefresh_implements n q)

/-- The residue refresh is SNI at the full order. -/
theorem refreshQ_isSNI (n q : ℕ) [NeZero q] :
    IsSNI (refreshQ n q) (n - 1) :=
  (refreshQ_refines n q).isSNI (modRefresh_isSNI n q)

/-- The residue refresh is PINI at every order. -/
theorem refreshQ_isPINI (n q t : ℕ) [NeZero q] :
    IsPINI (refreshQ n q) t :=
  (refreshQ_isSNI n q).isPINI_each_order t

/-- Uniform additive sharings are probing secure through the residue refresh. -/
theorem refreshQ_isProbingSecure (n q : ℕ) [NeZero q] :
    IsProbingSecure (refreshQ (n + 1) q) (addEncoding (n + 1) (ZMod q)) n :=
  (refreshQ_isSNI (n + 1) q).isProbingSecure (addEncoding_isPrivate n (ZMod q))

/-- The refresh has one residue port for every unordered share pair. -/
theorem refreshQ_portCount (n q : ℕ) :
    (modRefresh n q).randCount = n * (n - 1) / 2 :=
  modRefresh_randCount n q

/-- The cardinality of the refresh residue tape. -/
theorem refreshQ_tapeCard (n q : ℕ) [NeZero q] :
    Fintype.card (ResidueRefreshTape n q) =
      q ^ (n * (n - 1) / 2) := by
  rw [Fintype.card_fun, Fintype.card_fin, modRefresh_randCount]
  simp

/-- The gate count of the residue refresh. -/
theorem refreshQ_gateCount (n q : ℕ) :
    (modRefresh n q).size = n * (n - 1) :=
  modRefresh_size n q

/-- The modular network used by the residue multiplication. -/
abbrev residueMulNetwork (n q : ℕ) [NeZero q] :
    Network (ZMod q) n (Fin 2) ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) :=
  refreshMul ((modRefresh n q).toGadget (modInterp q))
    ((modMul n q).toGadget (modInterp q))

/-- The wire type of the selected multiplication network. -/
abbrev ResidueMulWire (n q : ℕ) [NeZero q] := (residueMulNetwork n q).Wire

/-- The random tape of the multiplication, including the empty first network tape. -/
abbrev ResidueMulNetworkTape (n q : ℕ) :=
  (PUnit × ResidueRefreshTape n q) × ResidueMulTape n q

/-- The equivalence between residue tapes and the random tape of the multiplication network. -/
noncomputable def residueMulTapeEquiv (n q : ℕ) [NeZero q] :
    ResidueMulNetworkTape n q ≃ (residueMulNetwork n q).Rand := by
  show ResidueMulNetworkTape n q ≃
      ((PUnit × (Fin (modRefresh n q).randCount → ZMod q)) ×
        (Fin (modMul n q).randCount → ZMod q))
  exact Equiv.prodCongr (Equiv.prodCongr (Equiv.refl PUnit)
      (residueRefreshTapeEquiv n q))
    (Equiv.piCongrRight (fun _ : Fin (modMul n q).randCount => residueFinEquiv q))

/-- ISW multiplication after a residue refresh. -/
noncomputable def mulQ (n q : ℕ) [NeZero q] :
    Gadget (Fin 2) (Fin 1) n n (ZMod q) (ResidueMulNetworkTape n q) (ResidueMulWire n q) where
  wire w x r :=
    (residueMulNetwork n q).select (Sum.inr : Fin 1 → _)|>.wire w x
      (residueMulTapeEquiv n q r)
  out := (residueMulNetwork n q).select (Sum.inr : Fin 1 → _)|>.out

/-- The residue multiplication is a tape reindexing of the modular network. -/
theorem mulQ_refines (n q : ℕ) [NeZero q] :
    (mulQ n q).Refines
      ((residueMulNetwork n q).select (Sum.inr : Fin 1 → _))
      (residueMulTapeEquiv n q) := by
  refine ⟨fun w => ⟨w, fun x r => rfl⟩, ?_⟩
  intro i j x r
  rfl

/-- The residue multiplication computes the product of the additive secrets. -/
theorem mulQ_implements (n q : ℕ) [NeZero q] :
    Implements (mulQ n q) (addEncoding n (ZMod q)) (addEncoding n (ZMod q))
      (fun s _ => s 0 * s 1) := by
  have hR : ImplementsWith ((modRefresh n q).toGadget (modInterp q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun s _ => s 0) := by
    intro x r a
    rw [Subsingleton.elim a 0]
    exact modRefresh_implements n q x r 0
  have hM : ImplementsWith ((modMul n q).toGadget (modInterp q))
      (fun _ : Fin 2 => addEncoding n (ZMod q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun s _ => s 0 * s 1) := by
    exact modMul_implements n q
  apply (mulQ_refines n q).implements
  exact (residueMulNetwork n q).implements_select
    (addEncoding n (ZMod q))
    (((), fun (s : Fin 1 → ZMod q) _ => s 0),
      fun (s : Fin 2 → ZMod q) _ => s 0 * s 1)
    ⟨⟨trivial, hR⟩, hM⟩ _

/-- The residue multiplication is PINI at every order. -/
theorem mulQ_isPINI (n q t : ℕ) [NeZero q] :
    IsPINI (mulQ n q) t :=
  (mulQ_refines n q).isPINI
    (((modRefresh_isSNI n q).refresh_mul_isPINI (modMul_isSNI n q)).each_order t)

/-- Uniform additive input sharings are probing secure through residue multiplication. -/
theorem mulQ_isProbingSecure (n q : ℕ) [NeZero q] :
    IsProbingSecure (mulQ (n + 1) q) (addEncoding (n + 1) (ZMod q)) n := by
  apply (mulQ_isPINI (n + 1) q n).isNI.isProbingSecure
  exact addEncoding_isPrivate n (ZMod q)

/-- The multiplication uses one refresh tape and one ISW tape. -/
theorem mulQ_portCount (n q : ℕ) :
    (modRefresh n q).randCount + (modMul n q).randCount = n * (n - 1) := by
  rw [modRefresh_randCount, modMul_randCount]
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  omega

/-- The multiplication residue tape has the product cardinality of the two source tapes. -/
theorem mulQ_tapeCard (n q : ℕ) [NeZero q] :
    Fintype.card (ResidueMulNetworkTape n q) =
      q ^ (n * (n - 1)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_punit,
    Fintype.card_fun, Fintype.card_fin, modRefresh_randCount,
    Fintype.card_fun, Fintype.card_fin, modMul_randCount]
  simp only [Fintype.card_fin]
  simp only [one_mul]
  rw [← pow_add]
  congr 1
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  omega

/-- The modular multiplication has `3*n^2 - 2*n` gates. -/
theorem mulQ_gateCount (n q : ℕ) :
    (modMul n q).size + 2 * n = 3 * n * n :=
  modMul_size n q

/-- The modular multiplication has `n^2` multiplication operations. -/
theorem mulQ_mulCount (n q : ℕ) :
    (modMul n q).countOps (fun op => !op.IsAddAffine) = n * n :=
  modMul_mulCount n q

end Masking.PINIModQ
