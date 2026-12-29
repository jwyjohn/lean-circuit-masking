/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectProgram

/-!
# PINI of embedded conversions

The parent can request more positions than the child's order. The
all-order PINI statement keeps every requested position and charges
at most one extra position per local probe, even in this case.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV Rec PINIJoined

variable {n m k N base : ℕ} {s t : Word.State k N} {xs ys : List WireId}
  {c : Circuit m k} {z : WireId}

/-- Carry the requested output indices back through an embedded PINI circuit. -/
theorem Rec.Trace.pini (h : Trace base c s t xs ys)
    (hc : IsPINI (c.toGadget (wordInterp k)) (m - 1))
    (hx : Known base s xs) (lx : xs.length = m) (room : base + s.nextRand + c.randCount ≤ N)
    (P : Finset WireId) (O : Finset (Fin m)) (hp : ∀ j ∈ P, Region base s t j) :
    ∃ A : Finset (Fin m), A.card ≤ P.card ∧
      Transfer base s t c.randCount (pick xs (O ∪ A)) (P ∪ pick ys O) := by
  have cover (j) : ∃ w, j ∈ P → ∀ x, valAt t x j = value base c s xs w x := by
    by_cases hj : j ∈ P
    · obtain ⟨w, hw⟩ := h.probe j (hp j hj)
      exact ⟨w, fun _ => hw⟩
    exact ⟨none, fun he => (hj he).elim⟩
  choose f hf using cover
  obtain ⟨A, ca, sim⟩ := hc.each_order _ (P.image f) O le_rfl
  have bound : base + t.nextRand ≤ N := by rw [h.step.rand, ← Nat.add_assoc]; exact room
  refine ⟨A, ca.trans Finset.card_image_le, ⟨_, _, h.step⟩, bound,
    fun j hj => ?_, fun a b hab => ?_⟩
  · exact (Finset.mem_union.mp hj).elim (fun hj => region_bound (hp j hj) bound)
      (fun hj => h.valid j (pick_mem h.len hj))
  obtain ⟨d, hd⟩ := (sim (fun _ => ports m s xs a) (fun _ => ports m s xs b)
    (fun _ _ hi => hab _ (mem_pick hi))).exists_equiv
  let G := c.toGadget (wordInterp k)
  refine ⟨d, fun x y hxa hyb hm j hj => ?_⟩
  have eq (w) (hw : w ∈ P.image f ∪ G.outWiresAt O) :
      value base c s xs w x = value base c s xs w y := by
    have ex : ports m s xs x = ports m s xs a := funext (hx.read lx hxa)
    have ey : ports m s xs y = ports m s xs b := funext (hx.read lx hyb)
    rw [value, value, ex, ey, hm]
    exact (congrFun (hd _) ⟨w, hw⟩).symm
  rcases Finset.mem_union.mp hj with hi | hi
  · rw [hf j hi, hf j hi]
    exact eq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  · obtain ⟨i, hio, rfl⟩ := Finset.mem_image.mp hi
    change ports m t ys x i = ports m t ys y i
    rw [h.out, h.out]
    exact eq _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(0, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hio⟩, rfl⟩))

namespace Direct

/-- Child circuit contract. Only random ports and valid output selections are needed. -/
structure Child (c : Circuit m k) : Prop where
  /-- Every output position has a wire. -/
  wf : c.WellFormed
  /-- Every declared random coordinate has a port. -/
  ports : ReadsRands c
  /-- Correct for each tape. -/
  correct : Implements (c.toGadget (wordInterp k)) (addEncoding m (BitVec k))
    (xorEncoding m k) (fun x => x)
  /-- Requested indices pass through the child. -/
  secure : IsPINI (c.toGadget (wordInterp k)) (m - 1)

private theorem truncate (ly : ys.length = m) (A : Finset (Fin n)) :
    ∃ B : Finset (Fin m), B.card ≤ A.card ∧
      ∀ j ∈ pick (ys ++ List.replicate (n - m) z) A, j ∈ pick ys B ∨ j = z := by
  let I := A.filter (fun i => i.val < m)
  let f (i : I) : Fin m := ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  refine ⟨I.attach.image f, Finset.card_image_le.trans ?_, fun j hj => ?_⟩
  · rw [Finset.card_attach]
    exact Finset.card_filter_le _ _
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have il : i.val < (ys ++ List.replicate (n - m) z).length := by
    rw [List.length_append, ly, List.length_replicate]
    omega
  rw [← List.getElem_eq_getD (h := il)]
  by_cases h : i.val < m
  · rw [List.getElem_append_left (by omega), List.getElem_eq_getD]
    let a : I := ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    exact Or.inl (mem_pick (Finset.mem_image_of_mem f (Finset.mem_attach I a)))
  · right
    rw [List.getElem_append_right (by omega), List.getElem_replicate]

/-- Below the parent budget, a refresh on the first padded operand
absorbs the core's requests to that operand. The child only needs PINI. -/
theorem run_first (hc : Child c) (hm : m ≤ n)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = m)
    (hr : base + s.nextRand + (c.randCount + n * (n - 1) / 2) ≤ N) :
    ∃ ds t d, first base z n c xs s = (ds, t) ∧
      Step s t (c.size + n * (n - 1)) (c.randCount + n * (n - 1) / 2) d ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, total t ds x = (xs.map (valAt s x)).sum) ∧
      Strong base n (c.randCount + n * (n - 1) / 2) s t xs ds := by
  have room : base + s.nextRand + c.randCount ≤ N := by omega
  obtain ⟨us, u, eu, hu⟩ := run_call c hc.wf hc.ports hx lx room
  have vu (x) := (hu.step.old x _ hz).trans (vz x)
  let pad := us ++ List.replicate (n - m) z
  have lp : pad.length = n := by simp [pad, hu.len, Nat.add_sub_of_le hm]
  have kp : Known base u pad := (hu.known hx lx room).append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hu.step.valid hz, vu⟩))
  obtain ⟨ds, t, et, ht, kt, lt, vt, st⟩ :=
    rowRefresh_transfer u pad kp lp (by rw [hu.step.rand]; omega)
  refine ⟨ds, t, _, (bind_run eu).trans et, hu.step.trans ht, kt, lt, fun x => ?_, fun P O hp h => ?_⟩
  · have e : xorSum (ports m u us x) = ∑ j, ports m s xs x j := hu.decode hc.correct x
    rw [vt, total_append, total_replicate x (vu x), total_eq _ _ hu.len, e,
      ← ports_list _ _ lx, List.sum_ofFn]
    simp
  obtain ⟨Q, R, cr, hq, hr', split⟩ := split_region s u t P hp
  obtain ⟨A, ca, ta⟩ := st R O hr' (by omega)
  obtain ⟨B, cb, sub⟩ := truncate (z := z) hu.len A
  have tb : Transfer base u t _ (pick us B) _ := ta.remove (by
    intro j hj
    exact (sub j hj).imp_right fun e => ⟨0, by rw [e]; exact vu⟩)
  obtain ⟨C, cc, tc⟩ := hu.pini hc.secure hx lx room Q B hq
  exact ⟨pick xs (B ∪ C), Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega)),
    fun _ hj => pick_mem lx hj, KS.join tc tb split Finset.Subset.rfl⟩

end Direct
end Masking.PINIConv
