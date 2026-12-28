/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting sources of two wires

A gate can merge at most two sets of sources. For any family of wire supports, its
union therefore has at most one source per member plus one per gate. Equality requires
the members to be disjoint. Two outputs that share a source improve the bound by one.
The source function identifies input aliases before counting.
-/

@[expose] public section

namespace Masking.A2BCost

open Cslib.Circuits Finset

variable {α : Type} [DecidableEq α] {k n g : ℕ}

private def Capacity (g : ℕ) (F : Finset α → Prop) : Prop :=
  ∀ S : Finset (Finset α), (∀ A ∈ S, F A) →
    (S.biUnion id).card ≤ g + S.card ∧
    ((S.biUnion id).card = g + S.card →
      ∀ A ∈ S, ∀ B ∈ S, ∀ x ∈ A, x ∈ B → A = B)

private theorem Capacity.extend {F : Finset α → Prop} (h : Capacity g F)
    (U : Finset (Finset α)) (hu : U.card ≤ 2) (hf : ∀ A ∈ U, F A) :
    Capacity (g + 1) (fun A => F A ∨ A = U.biUnion id) := by
  intro S hs
  let L := U.biUnion id
  by_cases hl : L ∈ S
  · let R := S.erase L
    have hr : R.card + 1 = S.card := card_erase_add_one hl
    have hR (A) (ha : A ∈ R) : F A :=
      (hs _ (mem_erase.mp ha).2).resolve_right (mem_erase.mp ha).1
    obtain ⟨bound, tight⟩ := h (U ∪ R) (by
      intro A ha
      exact (mem_union.mp ha).elim (hf A) (hR A))
    have he : S.biUnion id = (U ∪ R).biUnion id := by
      rw [union_biUnion]
      exact (congrArg (fun T : Finset (Finset α) => T.biUnion id)
        (insert_erase hl)).symm.trans biUnion_insert
    have hc := card_union_le U R
    rw [he]
    refine ⟨by omega, ?_⟩
    intro eq
    have hd : Disjoint U R := card_union_eq_card_add_card.mp (by omega)
    have ht := tight (by omega)
    have lifts (A) (ha : A ∈ S) (x) (hx : x ∈ A) :
        ∃ B ∈ U ∪ R, x ∈ B ∧ A = if B ∈ U then L else B := by
      by_cases e : A = L
      · subst A
        obtain ⟨B, hb, hx⟩ := mem_biUnion.mp hx
        exact ⟨B, mem_union_left _ hb, hx, (ite_eq_left hb).symm⟩
      · have hA : A ∈ R := mem_erase.mpr ⟨e, ha⟩
        exact ⟨A, mem_union_right _ hA, hx,
          (ite_eq_right (disjoint_left.mp hd.symm hA)).symm⟩
    intro A ha B hb x hx hy
    obtain ⟨C, hc, hx, e⟩ := lifts A ha x hx
    obtain ⟨D, hd, hy, f⟩ := lifts B hb x hy
    rw [e, f, ht C hc D hd x hx hy]
  · have hb := (h S (fun A ha => (hs A ha).resolve_right (by rintro rfl; exact hl ha))).1
    exact ⟨by omega, by omega⟩

private theorem capacity (p : Program (wordSignature k) n g) (src : Fin n → α) :
    Capacity g (fun A => ∃ w, (p.wireSupport w).image src = A) := by
  induction p with
  | empty =>
    intro S hs
    have singleton (A) (ha : A ∈ S) : ∃ a, A = {a} := by
      obtain ⟨w, rfl⟩ := hs A ha
      cases w with
      | input i => exact ⟨src i, by simp⟩
      | gate j => exact j.elim0
    constructor
    · refine card_biUnion_le.trans ?_
      have he : ∑ A ∈ S, (id A).card = ∑ _A ∈ S, 1 := by
        refine sum_congr rfl fun A ha => ?_
        obtain ⟨a, rfl⟩ := singleton A ha
        exact card_singleton _
      rw [he]
      simp
    · intro _ A ha B hb x hx hy
      obtain ⟨a, rfl⟩ := singleton A ha
      obtain ⟨b, rfl⟩ := singleton B hb
      rw [← mem_singleton.mp hx, ← mem_singleton.mp hy]
  | @gate g p l ih =>
    let U := univ.image fun i => (p.wireSupport (l.wires i)).image src
    have hu : U.card ≤ 2 := by
      refine card_image_le.trans ?_
      rw [card_univ, Fintype.card_fin]
      cases l.op <;> simp
    have step := ih.extend U hu (by
      intro A ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact ⟨l.wires i, rfl⟩)
    intro S hs
    apply step S
    intro A ha
    obtain ⟨w, rfl⟩ := hs A ha
    induction w using Wire.lastCases with
    | castSucc w => exact .inl ⟨w, by rw [Program.wireSupport_gate_castSucc]⟩
    | last =>
      right
      rw [Program.wireSupport_gate_last, Line.inputSupport, biUnion_image]
      ext x
      simp [U]

/-- Two wire supports with a common source contain at most `g + 1` distinct sources.
The map `src` can assign several input wires to the same source. -/
theorem card_union_support_le (p : Program (wordSignature k) n g) (src : Fin n → α)
    (w v : Wire n g) (x : α) (hw : x ∈ (p.wireSupport w).image src)
    (hv : x ∈ (p.wireSupport v).image src) :
    ((p.wireSupport w).image src ∪ (p.wireSupport v).image src).card ≤ g + 1 := by
  let A := (p.wireSupport w).image src
  let B := (p.wireSupport v).image src
  obtain ⟨h, eq⟩ := capacity p src {A, B} (by
    intro C hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨w, rfl⟩
    · exact ⟨v, rfl⟩)
  change (A ∪ B).card ≤ _
  by_cases e : A = B
  · simpa [e] using h
  · simp [e] at h
    by_contra hn
    apply e
    refine eq ?_ A (by simp) B (by simp) x hw hv
    simp [e]
    omega

end Masking.A2BCost
