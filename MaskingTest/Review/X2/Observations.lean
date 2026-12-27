/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Restriction of random and extended observations
-/

namespace MaskingTest.Review.X2

open Masking

variable {ι κ V R W : Type} {n m t : ℕ} [Fintype R] [DecidableEq V]

section Random

variable [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : Gadget ι κ n m V R W) (enc : Encoding n V)

private def view (P : Finset W) (s : ι → V) (p : ((i : ι) → enc.Sharing (s i)) × R) :=
  G.obs P (fun i => (p.1 i).val) p.2

/-- Failure means that two secrets give different distributions on the same wire set. -/
def Failure (P : Finset W) : Prop :=
  ∃ s s', ¬ SameDist (view G enc P s) (view G enc P s')

/-- Equality of observations descends to every subset. -/
theorem failure_mono {P Q : Finset W} (h : P ⊆ Q) (hp : Failure G enc P) :
    Failure G enc Q := by
  classical
  obtain ⟨s, s', hs⟩ := hp
  exact ⟨s, s', fun hq => hs (hq.comp (Finset.restrict₂ (π := fun _ => V) h))⟩

/-- Security rules out each failure set within the budget. -/
theorem no_small_failure (h : IsProbingSecure G enc t) (P : Finset W) (hp : P.card ≤ t) :
    ¬ Failure G enc P := by
  rintro ⟨s, s', hs⟩
  exact hs (h P hp s s')

end Random

section Robust

variable [DecidableEq W] (ext : W → Finset W) (keep : ∀ w, w ∈ ext w)

include keep in
private theorem cover (P : Finset W) : P ⊆ P.biUnion ext :=
  fun w hw => Finset.mem_biUnion.mpr ⟨w, hw, keep w⟩

include keep in
/-- Count each original probe once. The simulator sees its whole extension. -/
theorem standard_ni (G : Gadget ι κ n m V R W)
    (h : ∀ P : Finset W, P.card ≤ t →
      ∃ S : ι → Finset (Fin n), (∀ i, (S i).card ≤ P.card) ∧
        Simulatable (G.obs (P.biUnion ext)) S) : IsNI G t := by
  intro P hp
  obtain ⟨S, s, sim⟩ := h P hp
  exact ⟨S, s, sim.restrict_obs (cover ext keep P)⟩

include keep in
/-- Extending the joint observation preserves the standard SNI guarantee. -/
theorem standard_sni (G : Gadget ι κ n m V R W)
    (h : ∀ (P : Finset W) (O : Finset (κ × Fin m)), P.card + O.card ≤ t →
      ∃ S : ι → Finset (Fin n), (∀ i, (S i).card ≤ P.card) ∧
        Simulatable (G.obs ((P ∪ G.outWires O).biUnion ext)) S) : IsSNI G t := by
  intro P O hp
  obtain ⟨S, s, sim⟩ := h P O hp
  exact ⟨S, s, sim.restrict_obs (cover ext keep _)⟩

include keep in
/-- Restriction keeps the single family of indices allowed by PINI. -/
theorem standard_pini [Fintype κ] (G : Gadget ι κ n n V R W)
    (h : ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
      ∃ B : Finset (Fin n), B.card ≤ P.card ∧
        Simulatable (G.obs ((P ∪ G.outWiresAt A).biUnion ext)) (fun _ => A ∪ B)) :
    IsPINI G t := by
  intro P A hp
  obtain ⟨B, b, sim⟩ := h P A hp
  exact ⟨B, b, sim.restrict_obs (cover ext keep _)⟩

end Robust

end MaskingTest.Review.X2
