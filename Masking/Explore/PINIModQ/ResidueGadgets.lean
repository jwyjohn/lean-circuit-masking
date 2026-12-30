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

The arithmetic basis `modSignature q` already uses independent `ZMod q` ports. These declarations
give the sixth-pass names and expose the exact residue-port costs.
-/

@[expose] public section

namespace Masking.PINIModQ

open Masking

/-! The circuit basis uses `ZMod q` internally. The gadgets below replace every
random port by a `Fin q` port through the canonical equivalence. -/

/-- The residue tape for a refresh with `n` shares. -/
abbrev ResidueRefreshTape (n q : ℕ) := Fin (n * (n - 1) / 2) → Fin q

/-- The residue tape for the multiplication matrix. -/
abbrev ResidueMulTape (n q : ℕ) := Fin (n * (n - 1) / 2) → Fin q

noncomputable def residueRefreshTapeEquiv (n q : ℕ) [NeZero q] :
    ResidueRefreshTape n q ≃ Fin (n * (n - 1) / 2) → ZMod q :=
  Equiv.piCongrRight (fun _ => residueFinEquiv q)

noncomputable def residueMulTapeEquiv (n q : ℕ) [NeZero q] :
    ResidueMulTape n q ≃ Fin (n * (n - 1) / 2) → ZMod q :=
  Equiv.piCongrRight (fun _ => residueFinEquiv q)

/-- RefreshADD modulo `q` with one residue port for each unordered share pair. -/
noncomputable def refreshQ (n q : ℕ) [NeZero q] :
    Gadget (Fin 1) (Fin 1) n n (ZMod q) (ResidueRefreshTape n q)
      ((modRefresh n q).toGadget (modInterp q)).Wire where
  wire w x r := ((modRefresh n q).toGadget (modInterp q)).wire w x
    (residueRefreshTapeEquiv n q r)
  out := (modRefresh n q).toGadget (modInterp q).out

/-- The residue refresh is a reindexing of the `ZMod q` refresh. -/
theorem refreshQ_refines (n q : ℕ) [NeZero q] :
    refreshQ n q).Refines ((modRefresh n q).toGadget (modInterp q))
      (residueRefreshTapeEquiv n q) := by
  refine ⟨fun w => ⟨w, fun x r => rfl⟩, ?_⟩
  intro i j x r
  rfl

/-- PINI multiplication modulo `q`: refresh the first input, then use ISW multiplication. -/
noncomputable def mulQ (n q : ℕ) [NeZero q] :
    Gadget (Fin 2) (Fin 1) n n (ZMod q)
      (ResidueRefreshTape n q × ResidueMulTape n q)
      ((refreshMul ((modRefresh n q).toGadget (modInterp q))
        ((Masking.modMul n q).toGadget (modInterp q))).select (Sum.inr : Fin 1 → _)).Wire where
  wire w x r :=
    ((refreshMul ((modRefresh n q).toGadget (modInterp q))
      ((Masking.modMul n q).toGadget (modInterp q))).select (Sum.inr : Fin 1 → _)).wire w x
      ((residueRefreshTapeEquiv n q r.1, residueMulTapeEquiv n q r.2))
  out := ((refreshMul ((modRefresh n q).toGadget (modInterp q))
      ((Masking.modMul n q).toGadget (modInterp q))).select (Sum.inr : Fin 1 → _)).out

/-- The residue multiplication is a reindexing of the refresh and ISW network. -/
theorem mulQ_refines (n q : ℕ) [NeZero q] :
    mulQ n q).Refines
      ((refreshMul ((modRefresh n q).toGadget (modInterp q))
        ((Masking.modMul n q).toGadget (modInterp q))).select (Sum.inr : Fin 1 → _))
      ((residueRefreshTapeEquiv n q).prodCongr (residueMulTapeEquiv n q)) := by
  refine ⟨fun w => ⟨w, fun x r => rfl⟩, ?_⟩
  intro i j x r
  rfl

/-- The residue refresh preserves the additive secret. -/
theorem refreshQ_implements (n q : ℕ) [NeZero q] :
    Implements (refreshQ n q)
      (addEncoding n (ZMod q)) (addEncoding n (ZMod q)) (fun s => s) :=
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
    IsProbingSecure (refreshQ (n + 1) q)
      (addEncoding (n + 1) (ZMod q)) n :=
  (refreshQ_isSNI (n + 1) q).isProbingSecure (addEncoding_isPrivate n (ZMod q))

/-- Exact gate and residue-port counts of the refresh. -/
theorem refreshQ_cost (n q : ℕ) [NeZero q] :
    (modRefresh n q).size = n * (n - 1) ∧
      Fintype.card (ResidueRefreshTape n q) = q ^ (n * (n - 1) / 2) := by
  rw [modRefresh_size]
  simp [ResidueRefreshTape, Fintype.card_fun]

/-- The residue multiplication computes the product of the additive secrets. -/
theorem mulQ_implements (n q : ℕ) [NeZero q] :
    Implements (mulQ n q)
      (addEncoding n (ZMod q)) (addEncoding n (ZMod q)) (fun s _ => s 0 * s 1) :=
  have hR : ImplementsWith ((modRefresh n q).toGadget (modInterp q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun s _ => s 0) := by
    intro x r a
    rw [Subsingleton.elim a 0]
    exact modRefresh_implements n q x r 0
  have hM : ImplementsWith ((Masking.modMul n q).toGadget (modInterp q))
      (fun _ : Fin 2 => addEncoding n (ZMod q))
      (fun _ : Fin 1 => addEncoding n (ZMod q))
      (fun s _ => s 0 * s 1) := by
    exact modMul_implements n q
  apply (mulQ_refines n q).implements
  exact (refreshMul ((modRefresh n q).toGadget (modInterp q))
    ((Masking.modMul n q).toGadget (modInterp q))).implements_select
    (addEncoding n (ZMod q))
    (((), fun (s : Fin 1 → ZMod q) _ => s 0),
      fun (s : Fin 2 → ZMod q) _ => s 0 * s 1)
    ⟨⟨trivial, hR⟩, hM⟩ _

/-- The residue multiplication is PINI at every order. -/
theorem mulQ_isPINI (n q t : ℕ) [NeZero q] :
    IsPINI (mulQ n q) t :=
  (mulQ_refines n q).isPINI
    ((modRefresh_isSNI n q).refresh_mul_isPINI (modMul_isSNI n q)).each_order t

/-- Uniform additive sharings are probing secure through residue multiplication. -/
theorem mulQ_isProbingSecure (n q : ℕ) [NeZero q] :
    IsProbingSecure (mulQ (n + 1) q)
      (addEncoding (n + 1) (ZMod q)) n :=
  (mulQ_isPINI (n + 1) q n).isNI.isProbingSecure (addEncoding_isPrivate n (ZMod q))

/-- Exact gate, multiplication and residue-port counts of the multiplication. -/
theorem mulQ_cost (n q : ℕ) [NeZero q] :
    (modRefresh n q).size + (Masking.modMul n q).size + 2 * n = 4 * n * n - n ∧
      Fintype.card (ResidueRefreshTape n q) + Fintype.card (ResidueMulTape n q) =
        2 * q ^ (n * (n - 1) / 2) ∧
      (Masking.modMul n q).countOps (fun op => !op.IsAddAffine) = n * n := by
  have hr := modRefresh_size n q
  have hm := modMul_size n q
  have hm' : (Masking.modMul n q).size = 3 * n * n - 2 * n := by omega
  constructor
  · rw [show (refreshQ n q).size = n * (n - 1) from hr, hm']
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.mul_sub_left_distrib]
      simp only [Nat.mul_one]
      rw [Nat.add_assoc]
      rw [Nat.sub_add_cancel (by nlinarith : 2*(n+1) ≤ 3*(n+1)*(n+1))]
      rw [← Nat.sub_add_comm (by nlinarith : n+1 ≤ (n+1)*(n+1))]
      congr 1
      ring
  · simp [ResidueRefreshTape, ResidueMulTape, Fintype.card_fun]
    constructor
    · have he := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
      omega
    · exact modMul_mulCount n q

end Masking.PINIModQ
