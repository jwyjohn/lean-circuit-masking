/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.SparseProgram

/-!
# Simulation for the sparse propagate step

Only the suffix contains new gates. Requested output positions in the
prefix read the existing wires at the same indices.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Word BCZ Coron CGV

variable {n a k N base z : ℕ} {xs ys : List WireId}

private theorem selections (ha : a ≤ n) (lx : xs.length = n) (ly : ys.length = n - a)
    (O : Finset (Fin n)) :
    ∃ (B : Finset (Fin (n - a))) (f : Fin (n - a) → Fin n),
      pick (xs.take a ++ ys) O ⊆ pick ys B ∪ pick xs O ∧
      ∀ (ws : List WireId) (L : Finset (Fin (n - a))), ws.length = n →
        pick (ws.drop a) (B ∪ L) ⊆ pick ws (O ∪ L.image f) := by
  let f (i : Fin (n - a)) : Fin n := ⟨a + i.val, by omega⟩
  let B := Finset.univ.filter (fun i => f i ∈ O)
  have lt : (xs.take a).length = a := by rw [List.length_take]; omega
  refine ⟨B, f, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have l : i.val < (xs.take a ++ ys).length := by rw [List.length_append, lt, ly]; omega
    rw [← List.getElem_eq_getD (h := l)]
    by_cases h : i.val < a
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_eq_getD]
      exact Finset.mem_union_right _ (mem_pick hi)
    let u : Fin (n - a) := ⟨i.val - a, by omega⟩
    have e : f u = i := Fin.ext (Nat.add_sub_of_le (by omega))
    have hu : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; exact hi⟩
    rw [List.getElem_append_right (by omega), List.getElem_eq_getD, lt]
    exact Finset.mem_union_left _ (mem_pick hu)
  · intro ws L lw j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have l : i.val < (ws.drop a).length := by rw [List.length_drop, lw]; exact i.isLt
    have h : f i ∈ O ∪ L.image f := Finset.mem_union.mpr
      ((Finset.mem_union.mp hi).imp (fun h : i ∈ B => (Finset.mem_filter.mp h).2)
        (Finset.mem_image_of_mem f))
    rw [← List.getElem_eq_getD (h := l), List.getElem_drop, List.getElem_eq_getD]
    exact mem_pick h

/-- Request prefix aliases at their original input indices.
Only the suffix XOR gates introduce new probes in this step. -/
theorem run_propagate (s : Word.State k N) (ha : a ≤ n)
    (hx : Known base s xs) (hy : Known base s (List.replicate a z ++ ys))
    (lx : xs.length = n) (ly : a + ys.length = n) (hr : base + s.nextRand ≤ N) :
    let ws := List.replicate a z ++ ys
    ∃ ps t, propagate a xs ws s = (ps, t) ∧ Step s t (n - a) 0 0 ∧ Known base t ps ∧
      ps.length = n ∧ (∀ x, total t ps x = total s xs x ^^^ total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L) ∪ pick ws (O ∪ L)) (P ∪ pick ps O) := by
  intro ws
  have lw : ws.length = n := by simp [ws, ly]
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  have tail : Known base s (ws.drop a) := fun j hj => hy j (List.mem_of_mem_drop hj)
  obtain ⟨ts, t, et, ht, kt, lt, vt, st⟩ :=
    part_xor s _ _ right tail (show (xs.drop a).length = n - a by rw [List.length_drop, lx])
      (by rw [List.length_drop, lw]) hr
  refine ⟨xs.take a ++ ts, t, bind_run et, ht, (left.keep ht).append kt,
    by rw [List.length_append, List.length_take, lx, lt]; omega, fun x => ?_, fun P O hp => ?_⟩
  · have e : ws.drop a = ys := by
      simpa only [List.length_replicate] using
        List.drop_left (l₁ := List.replicate a z) (l₂ := ys)
    rw [total_append, total_keep ht left.valid, vt, e, ← BitVec.xor_assoc,
      ← total_append, List.take_append_drop]
  obtain ⟨B, f, out, inp⟩ := selections ha lx lt O
  obtain ⟨L, cl, tr⟩ := st P B hp
  have h := tr.frame (pick xs O) hx (fun _ hj => pick_mem lx hj)
  refine ⟨L.image f, Finset.card_image_le.trans cl, h.mono ?_ ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_union.mpr
        ((Finset.mem_union.mp hj).imp (fun h => inp xs L lx h) (fun h => inp ws L lw h))
    rw [pick_union]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
  · rw [Finset.union_assoc]
    exact Finset.union_subset_union Finset.Subset.rfl out

end Masking.PINIConv.Direct
