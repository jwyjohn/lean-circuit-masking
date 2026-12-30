/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectOutput

/-!
# Joint observations of internal wires and early outputs

Treat extra requests from the core as internal probes in the right
child. When the requested outputs leave enough positions at the end,
the right child can simulate them within the internal budget.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ Coron CGV Rec

variable {n a b k N base z : ℕ} {s t : Word.State k N} {xs ys : List WireId}

/-- An output lies in the left half or has more later positions than internal probes. -/
def Early (p : ℕ) (O : Finset (Fin n)) : Prop :=
  ∀ i ∈ O, i.val < n/2 ∨ i.val + p + 1 < n

/-- Below the share count, the SNI budget holds for early outputs.
This predicate requires `Early` even when the probe set is empty. -/
def Joint (c : Circuit n k) : Prop :=
  let G := c.toGadget (wordInterp k)
  ∀ P (O : Finset (Fin n)), P.card + O.card < n → Early P.card O →
    ∃ A : Finset (Fin n), A.card ≤ P.card ∧
      Simulatable (G.obs (P ∪ G.outWiresAt O)) (fun _ => A)

private theorem room_of_early {p : ℕ} {O : Finset (Fin n)} (h : O.Nonempty)
    (hO : ∀ i ∈ O, i.val + p + 1 < n) : p + O.card < n := by
  obtain ⟨j,hj⟩ := h
  have := hO j hj
  have l : O.card ≤ (Finset.range (n-(p+1))).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi => Finset.mem_range.mpr ?_) ?_
    · have := hO i hi
      omega
    exact fun _ _ _ _ e => Fin.ext e
  rw [Finset.card_range] at l
  omega

private theorem joint_sim {c : Circuit n k} (hc : Child c) (h : Joint c) :
    let G := c.toGadget (wordInterp k)
    ∀ P (O : Finset (Fin n)), (∀ i ∈ O, i.val + P.card + 1 < n) →
      ∃ A : Finset (Fin n), A.card ≤ P.card ∧
        Simulatable (G.obs (P ∪ G.outWiresAt O)) (fun _ => A) := by
  intro G P O hO
  by_cases ho : O.Nonempty
  · exact h P O (room_of_early ho hO) (fun i hi => .inr (hO i hi))
  rw [Finset.not_nonempty_iff_eq_empty.mp ho]
  obtain ⟨A,ha,hs⟩ := hc.secure.each_order P.card P ∅ (by simp)
  exact ⟨A,ha,by simpa only [Finset.empty_union] using hs⟩

/-- Right child transfer. The set Y contains extra indices requested by the core. -/
theorem joint_call {c : Circuit b k} (h : Trace base c s t xs ys) (hc : Child c)
    (hj : Joint c) (hx : Known base s xs) (lx : xs.length = b)
    (room : base + s.nextRand + c.randCount ≤ N) (P : Finset WireId) (O Y : Finset (Fin b))
    (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ i ∈ O, i.val + (P.card + Y.card) + 1 < b) :
    ∃ A : Finset (Fin b), A.card ≤ P.card + Y.card ∧
      Transfer base s t c.randCount (pick xs A) (P ∪ pick ys (O ∪ Y)) := by
  have cover (j) : ∃ w, j ∈ P → ∀ x, valAt t x j = value base c s xs w x := by
    by_cases hi : j ∈ P
    · obtain ⟨w,hw⟩ := h.probe j (hp j hi)
      exact ⟨w,fun _ => hw⟩
    exact ⟨none,fun hi' => (hi hi').elim⟩
  choose f hf using cover
  let G := c.toGadget (wordInterp k)
  let Q := P.image f ∪ Y.image (G.out 0)
  have cq : Q.card ≤ P.card + Y.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  obtain ⟨A,ca,sim⟩ := joint_sim hc hj Q O (fun i hi => by have := ho i hi; omega)
  have bound : base + t.nextRand ≤ N := by rw [h.step.rand, ← Nat.add_assoc]; exact room
  refine ⟨A,ca.trans cq,⟨_,_,h.step⟩,bound,fun j he => ?_,fun u v huv => ?_⟩
  · exact (Finset.mem_union.mp he).elim (fun hi => region_bound (hp j hi) bound)
      (fun hi => h.valid j (pick_mem h.len hi))
  obtain ⟨e,he⟩ := (sim (fun _ => ports b s xs u) (fun _ => ports b s xs v)
    (fun _ _ hi => huv _ (mem_pick hi))).exists_equiv
  refine ⟨e,fun x y hx' hy' hm j hj' => ?_⟩
  have eq (w) (hw : w ∈ Q ∪ G.outWiresAt O) :
      value base c s xs w x = value base c s xs w y := by
    have ex : ports b s xs x = ports b s xs u := funext (hx.read lx hx')
    have ey : ports b s xs y = ports b s xs v := funext (hx.read lx hy')
    rw [value, value, ex, ey, hm]
    exact (congrFun (he _) ⟨w,hw⟩).symm
  rcases Finset.mem_union.mp hj' with hi | hi
  · rw [hf j hi,hf j hi]
    exact eq _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hi)))
  obtain ⟨i,hio,rfl⟩ := Finset.mem_image.mp hi
  change ports b t ys x i = ports b t ys y i
  rw [h.out,h.out]
  apply eq
  rcases Finset.mem_union.mp hio with hi | hi
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(0,i),Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (G.out 0) hi))

/-- Remove the zero prefix from both the requested and the extra indices. -/
theorem joint_shift {p : ℕ} (hn : a + b = n) (ha : a = n/2) (ly : ys.length = b)
    (O Y : Finset (Fin n)) (ho : Early p O) :
    ∃ U V : Finset (Fin b), V.card ≤ Y.card ∧ (∀ i ∈ U, i.val + p + 1 < b) ∧
      ∀ j ∈ pick (List.replicate a z ++ ys) (O ∪ Y), j ∈ pick ys (U ∪ V) ∨ j = z := by
  let f (i : Fin b) : Fin n := ⟨a+i.val,by omega⟩
  let cut (S : Finset (Fin n)) := Finset.univ.filter (fun i => f i ∈ S)
  refine ⟨cut O,cut Y,?_,?_,?_⟩
  · refine Finset.card_le_card_of_injOn f (fun i hi => (Finset.mem_filter.mp hi).2) ?_
    intro i _ j _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : a+i.val = a+j.val))
  · intro i hi
    have := ho (f i) (Finset.mem_filter.mp hi).2
    dsimp [f] at this
    omega
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have l : i.val < (List.replicate a z ++ ys).length := by simp [ly,hn]
  rw [← List.getElem_eq_getD (h := l)]
  by_cases h : i.val < a
  · right
    rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
  left
  let u : Fin b := ⟨i.val-a,by omega⟩
  have e : f u = i := Fin.ext (Nat.add_sub_of_le (by omega))
  have hu : u ∈ cut O ∪ cut Y := by simpa [cut,e] using (Finset.mem_union.mp hi)
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h), List.getElem_eq_getD,
    List.length_replicate]
  exact mem_pick hu

end Masking.PINIConv.Direct
