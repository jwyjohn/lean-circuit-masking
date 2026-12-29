/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Parameter checks for PINI randomness bounds

The theorem and examples are kernel proofs. The guards at the end are compiled evaluations.
-/

namespace MaskingTest.Review.P1

open Masking Masking.PINILimits

/-! ### The domain of the minimum -/

private def noTapes : Gadget (Fin 1) (Fin 1) 2 2 (BitVec 2) Empty (Fin 2) where
  wire _ _ r := r.elim
  out _ j := j

example :
    Implements noTapes (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s) ∧
      IsPINI noTapes 1 ∧ Fintype.card Empty = 0 := by
  refine ⟨fun _ r => r.elim, ?_, by simp⟩
  intro P A _
  exact ⟨∅, by simp, simulatable_of_pointwise fun _ _ _ r => r.elim⟩

example :
    Implements (evenMaskA2BAt (show 0 ≤ 1 by decide) 2) (addEncoding 2 (BitVec 2))
      (xorEncoding 2 2) (fun s => s) ∧
    IsPINI (evenMaskA2BAt (show 0 ≤ 1 by decide) 2) 0 ∧
    ¬ 2 ∣ Fintype.card (Fin 0 → EvenWord 2) :=
  ⟨evenMaskA2BAt_implements _ _, evenMaskA2BAt_isPINI _ _, by rw [card_evenWords]; decide⟩

example :
    Implements (evenMaskA2B 2 1) (addEncoding 3 (BitVec 1)) (xorEncoding 3 1) (fun s => s) ∧
    IsPINI (evenMaskA2B 2 1) 1 ∧ ¬ 2 ∣ Fintype.card (Fin 2 → EvenWord 1) :=
  ⟨evenMaskA2B_implements _ _, evenMaskA2B_isPINI _ _ _, by rw [card_evenWords]; decide⟩

example : Fintype.card (Fin 1 → EvenWord 0) = 1 ∧
    Fintype.card (Fin 1 → BitVec 0) = 1 := by
  rw [card_evenWords, Fintype.card_fun, card_word, Fintype.card_fin]
  decide

example :
    Implements ((RandomFreeB2A.wordB2A 2).toGadget (wordInterp 2))
      (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s) ∧
    IsPINI ((RandomFreeB2A.wordB2A 2).toGadget (wordInterp 2)) 0 ∧
    (RandomFreeB2A.wordB2A 2).randCount = 0 :=
  ⟨RandomFreeB2A.wordB2A_implements 2, MixedPINI.isPINI_zero _, RandomFreeB2A.wordB2A_randCount 2⟩

example : IsPINI (evenMaskA2B 2 2) 2 ∧
    Implements (evenMaskA2B 2 2) (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) (fun s => s) ∧
    Fintype.card (Fin 2 → EvenWord 2) = 4 :=
  ⟨evenMaskA2B_isPINI _ _ _, evenMaskA2B_implements _ _, card_evenWords 2 2⟩

example (x : Fin 1 → Fin 3 → BitVec 2) (r : Bool) :
    (oneBitA2B 2 2).wire 2 x r = x 0 2 := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, oneBitA2B_wire_succ]
  simp [show BitVec.twoPow 2 2 = 0 by decide]

/-! ### Consistency of output tuples -/

private def fixed : Encoding 2 Bool := ⟨fun _ => false⟩

example :
    let G := Gadget.wiring (Fin 1) 2 Bool
    let x := fun (_ : Fin 1) (_ : Fin 2) => false
    let v := ![true, false]
    Implements G fixed fixed (fun s => s) ∧ IsPINI G 1 ∧
      fixed.decode (x 0) = fixed.decode v ∧
      (∀ j : Fin 2, j ≠ 0 → x 0 j = v j) ∧
      count (fun r => G.output x r 0) (x 0) = 1 ∧ count (fun r => G.output x r 0) v = 0 := by
  refine ⟨fun _ _ _ => rfl, isPINI_wiring 1, rfl, ?_, ?_, ?_⟩ <;> decide

/-! ### The single intermediate sharing in the composition rule -/

example :
    let G := Gadget.dup (Fin 2) 2 (BitVec 1)
    let H := (iswMul 2 1).toGadget (wordInterp 1)
    IsPINI G 1 ∧ IsSNI H 1 ∧ ¬ IsSNI (H.comp G) 1 := by
  have h := iswMul_comp_dup_not_isNI 2 1 1 le_rfl le_rfl (by decide)
  exact ⟨isPINI_dup 1, h.1, fun hs => h.2.2 hs.isNI⟩

/-! ### The extra condition for SNI -/

/-- PINI pays for the support outside the output indices. SNI also pays for the overlap. -/
theorem isSNI_iff_isPINI_and_overlap {n t : ℕ} {V R W : Type*}
    [Fintype R] [DecidableEq V] [DecidableEq W] (G : Gadget (Fin 1) (Fin 1) n n V R W) :
    IsSNI G t ↔ IsPINI G t ∧
      ∀ (P : Finset W) (O : Finset (Fin 1 × Fin n)), P.card + O.card ≤ t →
        let S := simSupport (G.obs (P ∪ G.outWires O)) 0
        let A := O.image Prod.snd
        (S ∩ A).card ≤ P.card - (S \ A).card := by
  constructor
  · intro h
    refine ⟨h.isPINI, ?_⟩
    intro P O hPO S A
    have hS : S.card ≤ P.card := isSNI_iff_card_simSupport.mp h P O hPO 0
    have he := Finset.card_sdiff_add_card_inter S A
    omega
  · rintro ⟨hp, ho⟩
    apply isSNI_iff_card_simSupport.mpr
    intro P O hPO i
    rw [Subsingleton.elim i 0]
    let S := simSupport (G.obs (P ∪ G.outWires O)) 0
    let A := O.image Prod.snd
    obtain ⟨B, hB, hs⟩ := hp P A ((Nat.add_le_add_left Finset.card_image_le _).trans hPO)
    have hw : P ∪ G.outWires O ⊆ P ∪ G.outWiresAt A := by
      apply Finset.union_subset_union_right
      apply Finset.image_subset_image
      exact fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have hS : S \ A ⊆ B := fun j hj => by
      obtain ⟨hj, ha⟩ := Finset.mem_sdiff.mp hj
      exact (Finset.mem_union.mp ((hs.restrict_obs hw).simSupport_subset 0 hj)).resolve_left ha
    have h₁ := (Finset.card_le_card hS).trans hB
    have h₂ : (S ∩ A).card ≤ P.card - (S \ A).card := ho P O hPO
    have he := Finset.card_sdiff_add_card_inter S A
    change S.card ≤ P.card
    omega

private def parityPair : Gadget (Fin 1) (Fin 1) 3 3 Bool Bool (Fin 3) where
  wire i x r := ![r, r ^^ x 0 0 ^^ x 0 1 ^^ x 0 2, false] i
  out _ _ := 2

example : ¬ IsSNI parityPair 2 ∧
    ∀ (P : Finset (Fin 3)) (O : Finset (Fin 1 × Fin 3)), P.card + O.card ≤ 2 →
      let S := simSupport (parityPair.obs (P ∪ parityPair.outWires O)) 0
      let A := O.image Prod.snd
      (S ∩ A).card ≤ P.card - (S \ A).card := by
  constructor
  · intro h
    obtain ⟨T, hT, hs⟩ := h.isNI {0, 1} (by decide)
    have hn : ∀ B : Finset (Fin 3), B.card ≤ 2 →
        ¬ Simulatable (parityPair.obs {0, 1}) (fun _ => B) := by decide +kernel
    exact hn (T 0) ((hT 0).trans (by decide))
      (hs.mono fun i => by rw [Subsingleton.elim i 0])
  · intro P O hPO S A
    by_cases ho : O = ∅
    · have hA : A = ∅ := by simp [A, ho]
      simp [hA]
    have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp ho)
    obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.mp (show P.card ≤ 1 by omega)
    have hwire : ∀ j : Fin 3, Simulatable (parityPair.obs {j, 2}) (fun _ => ∅) := by
      decide +kernel
    have hsub : P ∪ parityPair.outWires O ⊆ {w, 2} := by
      refine Finset.union_subset (hw.trans ?_) ?_
      · simp
      · intro j hj
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
        simp [parityPair]
    have he : S = ∅ := Finset.subset_empty.mp (((hwire w).restrict_obs hsub).simSupport_subset 0)
    simp [he]

/-! ### Compiled checks on three shares of width two -/

private def collision :=
  maskGadget (M := EvenWord 2) 2 xorSum Subtype.val (fun _ : Fin 2 => 0)

#guard decide (Implements collision (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) fun s => s)
#guard !decide (IsPINI collision 2)
#guard decide (IsPINI (evenMaskA2BAt (show 1 ≤ 2 by decide) 2) 1)
#guard !decide (IsPINI (evenMaskA2BAt (show 1 ≤ 2 by decide) 2) 2)
#guard decide (∀ x r, (evenMaskB2AAt (show 1 ≤ 2 by decide) 2).output x r 0 2 = x 0 2)

end MaskingTest.Review.P1
