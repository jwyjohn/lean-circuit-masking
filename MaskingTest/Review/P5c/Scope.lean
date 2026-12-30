/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RoundTrips
import Masking.Explore.PINIModQ.Change
import Masking.Explore.PINIModQ.Minimum
import Masking.Explore.PINIModQ.OutputFit
import Masking.Explore.PINIModQ.FoldWidth

/-! # Scope of the residue decoder and the random word bounds -/

namespace MaskingTest.Review.P5c
open Masking Masking.BCZ Masking.PINIModQ

variable {k q : ℕ} [NeZero q]

private def fibre (h : 2 * (2^k - 1) < q) (s : ZMod q) :
    (addEncoding 2 (BitVec k)).Sharing (residueWord k s) ≃ CanonicalSharing 2 k s where
  toFun x := ⟨x.val, fun i => by have := (x.val i).isLt; omega,
    by rw [wide_modulus 2 k q h]; exact x.property⟩
  invFun y := ⟨y.val, by rw [← wide_modulus 2 k q h]; exact y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- When the modulus exceeds all input sums, both refreshes meet the entire contract. -/
theorem refresh_roundTrips (h : 2 * (2^k - 1) < q) :
    RoundTrips q ((fullRefresh 2 k).toGadget (wordInterp k))
      ((addRefreshTwo k).toGadget (wordInterp k)) := by
  have u := fullRefresh_isSNI 2 k
  have d := addRefreshTwo_isSNI k
  refine ⟨?_, ?_, ⟨u,d⟩, fun t => ⟨u.isPINI_each_order t, d.isPINI_each_order t⟩,
    fun _ => ⟨u.isProbingSecure (xorEncoding_isPrivate 1 k), ?_⟩⟩
  · intro x r i _
    rw [Subsingleton.elim i 0]
    exact fullRefresh_implements 2 k x r 0
  · intro x r i _
    rw [Subsingleton.elim i 0, wide_modulus 2 k q h]
    refine ⟨fun j => ?_, addRefreshTwo_implements k x r 0⟩
    have := (((addRefreshTwo k).toGadget (wordInterp k)).output x r 0 j).isLt
    omega
  · intro P hp s t v
    let e (a : Fin 1 → ZMod q) :=
      (Equiv.piCongrRight fun i => fibre h (a i)).prodCongr
        (Equiv.refl (Fin (addRefreshTwo k).randCount → BitVec k))
    rw [← count_comp_equiv (e s), ← count_comp_equiv (e t),
      ← Fintype.card_congr (e s), ← Fintype.card_congr (e t)]
    exact d.isProbingSecure (addEncoding_isPrivate 1 (BitVec k)) P hp
      (fun i => residueWord k (s i)) (fun i => residueWord k (t i)) v

/-- Even with the full contract, the arithmetic refresh can change the natural residue. -/
theorem changed_residue :
    let D := (addRefreshTwo 1).toGadget (wordInterp 1)
    let x := fun _ : Fin 1 => ![0#1,0]
    let y := D.output x (fun _ => 1) 0
    RoundTrips 3 ((fullRefresh 2 1).toGadget (wordInterp 1)) D ∧
      ResidueShares 3 (x 0) ∧ ResidueShares 3 y ∧
      (residueEncoding 2 1 3).decode y = (residueEncoding 2 1 3).decode (x 0) ∧
      (∑ i, (y i).toNat) % 3 ≠ (∑ i, (x 0 i).toNat) % 3 := by
  refine ⟨refresh_roundTrips (by decide), ?_⟩
  dsimp only
  have out : ((addRefreshTwo 1).toGadget (wordInterp 1)).output
      (fun _ => ![0#1,0]) (fun _ => 1) 0 = ![1,1] :=
    addRefreshTwo_output 1 (fun _ => ![0#1,0]) (fun _ => 1)
  rw [out]
  unfold ResidueShares
  decide

private def constant (k : ℕ) : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) Unit Unit where
  wire _ _ _ := 0
  out _ _ := ()

example : OutputsSimulatable (constant 1) 1 ∧ ¬ CorrectB2AQ 3 (constant 1) ∧
    2^1 < (3 : ℕ) := by
  refine ⟨fun _ _ _ _ _ => SameDist.refl _, ?_, by decide⟩
  exact fun hc => absurd (fit_of_outputs (by decide) hc (fun _ _ _ _ _ => SameDist.refl _))
    (by decide)

example : Nonempty (PairedInputs (residueEncoding 2 2 2) (ResidueShares 2) (ZMod 2)) ∧
    IsNI (constant 2) 1 ∧ ¬ 3 ∣ Fintype.card (ZMod 2) * Fintype.card Unit ∧
    ¬ 2 ∣ Fintype.card Unit := by
  refine ⟨⟨pairedResidues 0 (by decide) (by decide)⟩,
    fun _ _ => ⟨fun _ => ∅, by simp, fun _ _ _ => SameDist.refl _⟩, ?_⟩
  rw [ZMod.card, Fintype.card_unit]
  decide

example : let c := minRandA2BQ 1 2
    c.WellFormed ∧ c.Complete ∧ CorrectA2BQ 2 (c.toGadget (wordInterp 1)) ∧
      IsNI (c.toGadget (wordInterp 1)) 1 ∧ c.randCount = 0 := by
  obtain ⟨a,b,c,d,e⟩ := minRandA2BQ_spec 1 2 1 (by decide) (by decide)
  exact ⟨a,b,c,d.isNI,e⟩

example : wordFold 5 [2#3,0,0] = 0 := by decide
example : changeRow (1 : ZMod 3) 1 1#1 1 = 0 := by decide

end MaskingTest.Review.P5c
