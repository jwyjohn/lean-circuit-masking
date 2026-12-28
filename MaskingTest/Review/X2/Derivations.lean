/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Review.X2.Uniform

/-!
# Further derivations from the research notes
-/

namespace MaskingTest.Review.X2

open Masking

example (n k : ℕ) (hn : 1 ≤ n) :
    (bczB2A n k).randCount + n + 2 = 3 * 2 ^ (n - 1) := by
  rw [bczB2A_randCount, bczRand_closed n hn]

/-- A single intermediate sharing suffices for NI after SNI to give SNI. -/
theorem ni_after_sni {ι κ μ V R₁ R₂ W₁ W₂ : Type} {m n l t : ℕ}
    [Unique κ] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂] [Fintype R₁] [Fintype R₂]
    {G₁ : Gadget ι κ m n V R₁ W₁} {G₂ : Gadget κ μ n l V R₂ W₂}
    (h₁ : IsSNI G₁ t) (h₂ : IsNI G₂ t) : IsSNI (G₂.comp G₁) t := by
  intro P O h
  let Q := P.toRight ∪ G₂.outWires O
  have hq : P.toLeft.card + Q.card ≤ t := by
    have bound : Q.card ≤ P.toRight.card + (G₂.outWires O).card := Finset.card_union_le _ _
    have outs := G₂.card_outWires_le O
    have part := Finset.card_toLeft_add_card_toRight (u := P)
    omega
  obtain ⟨S, hs, sim⟩ := h₂.comp_isSNI_tight h₁ P.toLeft Q hq
  refine ⟨S, fun i => (hs i).trans Finset.card_toLeft_le, sim.restrict_obs ?_⟩
  apply Finset.union_subset
  · exact Finset.subset_disjSum.mpr ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.inr_mem_disjSum.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

/-- Bitwise multiplication attains each total. This gives the SNI sample bound. -/
theorem sni_product_dvd {R W : Type} {d k : ℕ} [Fintype R] [DecidableEq W]
    (G : Gadget (Fin 2) (Fin 1) (d+1) (d+1) (BitVec k) R W)
    (ok : Implements G (xorEncoding (d+1) k) (xorEncoding (d+1) k)
      (fun s _ => s 0 &&& s 1)) (sni : IsSNI G d) : (2 ^ k) ^ d ∣ Fintype.card R := by
  obtain ⟨b, hb⟩ := xorEncoding_isSurjective d k (BitVec.allOnes k)
  have hit (y : Fin (d+1) → BitVec k) :
      ∃ a, ∀ r, xorSum (G.output a r 0) = xorSum y := by
    refine ⟨![y, b], ?_⟩
    intro r
    have h := ok ![y, b] r 0
    change xorSum _ = xorSum y &&& (xorEncoding (d+1) k).decode b at h
    rw [hb, BitVec.and_allOnes] at h
    exact h
  let T := (Finset.univ : Finset (Fin (d+1))).erase 0
  have ht : T.card = d := by simp [T, Finset.card_erase_of_mem]
  have h := tuple_dvd (uniform_of_sni G sni hit 0 T ht)
  rw [ht, Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin] at h
  exact h

/-! At order one there are four equally likely pairs of masks. The first check expresses
the effect of the two possible output totals. The second check uses the vanishing of
a bilinear form when either operand is zero. -/

#guard decide (∀ f g : Bool × Bool → Bool,
  SameDist f g → SameDist f (fun p => !(g p)) → IsUniform f)

#guard decide (∀ f : Bool × Bool → Bool,
  (∀ y, f (false, y) = false) → (∀ x, f (x, false) = false) → ¬ IsUniform f)

end MaskingTest.Review.X2
