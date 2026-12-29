/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectTransfer

/-!
# Merging two blocks with disjoint indices

The first operand has a strong transfer through its refresh. On the
second operand subtract the length of the zero prefix when selecting
child outputs. Add that length back when requesting the parent inputs.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ Coron CGV Rec PINIModQ

variable {n a b k N base z r : ℕ} {s t : Word.State k N} {xs ys : List WireId}

/-- Regional PINI with an extra set of input wires in addition to the requested indices. -/
def Isolated (base n r : ℕ) (s t : Word.State k N) (xs ds : List WireId) : Prop :=
  ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
    P.card + O.card < n → ∃ A : Finset WireId, A.card ≤ P.card ∧ (∀ j ∈ A, j ∈ xs) ∧
      Transfer base s t r (A ∪ pick xs O) (P ∪ pick ds O)

/-- Contract for an adder core on a second operand with a zero prefix. -/
def Core.Sound (op : Core k) : Prop :=
  ∀ {n a N base z : ℕ} {s : Word.State k N} {xs ys : List WireId},
    a ≤ n → z < N + s.size → (∀ x, valAt s x z = 0) →
    Known base s xs → Known base s ys → xs.length = n → a + ys.length = n →
    base + s.nextRand + prefixRand n k ≤ N →
    ∃ ds t l, op.run base a xs (List.replicate a z ++ ys) s = (ds, t) ∧
      Step s t (prefixGates n k - op.saved a) (prefixRand n k) l ∧
      Known base t ds ∧ ds.length = n ∧
      (∀ x, total t ds x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t (prefixRand n k)
            (pick xs (O ∪ X) ∪ pick (List.replicate a z ++ ys) (O ∪ Y)) (P ∪ pick ds O)

/-- The embedded compact core preserves the two separate index budgets. -/
theorem dense_sound (k : ℕ) : (dense k).Sound := by
  intro n a N base z s xs ys _ hz vz hx hy lx ly hr
  have kp : Known base s (List.replicate a z ++ ys) := Known.append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hz, vz⟩)) hy
  obtain ⟨ds, t, et, ht, kt, lt, vt, st⟩ :=
    prefix_transfer s _ _ hx kp lx (by simp [ly]) hr
  refine ⟨ds, t, _, et, ht, kt, lt, fun x => ?_, st⟩
  rw [vt, total_append, total_replicate x (vz x)]
  simp

private theorem shift (hn : a + b = n) (lx : xs.length = n) (ly : ys.length = b)
    (O : Finset (Fin n)) :
    ∃ B : Finset (Fin b), pick (xs.drop a) B ⊆ pick xs O ∧
      ∀ j ∈ pick (List.replicate a z ++ ys) O, j ∈ pick ys B ∨ j = z := by
  let f (i : Fin b) : Fin n := ⟨a + i.val, by omega⟩
  let B := Finset.univ.filter (fun i => f i ∈ O)
  refine ⟨B, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have h := (Finset.mem_filter.mp hi).2
    have l : i.val < (xs.drop a).length := by rw [List.length_drop]; omega
    rw [← List.getElem_eq_getD (h := l), List.getElem_drop, List.getElem_eq_getD]
    exact mem_pick h
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have l : i.val < (List.replicate a z ++ ys).length := by simp [ly, hn]
    rw [← List.getElem_eq_getD (h := l)]
    by_cases h : i.val < a
    · right
      rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
    left
    let u : Fin b := ⟨i.val - a, by omega⟩
    have e : f u = i := Fin.ext (Nat.add_sub_of_le (by omega))
    have hu : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; exact hi⟩
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h), List.getElem_eq_getD,
      List.length_replicate]
    exact mem_pick hu

/-- One split retains the original input indices for the unrefreshed operand. -/
theorem run_merge {op : Core k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d)
    (hn : a + b = n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + words k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t l, op.merge base z n c d xs s = (ds, t) ∧
      Step s t (c.size + n * (n - 1) + d.size + (prefixGates n k - op.saved a)) r l ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, total t ds x = (xs.map (valAt s x)).sum) ∧
      Isolated base n r s t xs ds := by
  unfold words at cost
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  have ld : (xs.drop a).length = b := by rw [List.length_drop]; omega
  obtain ⟨us, u, _, eu, hu, ku, lu, vu, su⟩ := run_first hc (show a ≤ n by omega)
    hz vz left (by rw [List.length_take]; omega) (by omega)
  have room : base + u.nextRand + d.randCount ≤ N := by rw [hu.rand]; omega
  obtain ⟨vs, v, ev, hv⟩ := run_call d hd.wf hd.ports (right.keep hu) ld room
  have huv := hu.trans hv.step
  have zv (x) := (huv.old x _ hz).trans (vz x)
  obtain ⟨ds, t, _, et, ht, kt, lt, vt, st⟩ := sound (show a ≤ n by omega)
    (huv.valid hz) zv (ku.keep hv.step) (hv.known (right.keep hu) ld room)
    lu (by rw [hv.len, hn]) (by rw [huv.rand]; omega)
  refine ⟨ds, t, _, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast rfl (by omega) rfl, kt, lt, fun x => ?_, fun P O hp h => ?_⟩
  · have vv : xorSum (ports b v vs x) = ∑ j, ports b u (xs.drop a) x j :=
      hv.decode hd.correct x
    rw [vt, total_keep hv.step ku.valid, vu, total_eq _ _ hv.len, vv, ← List.sum_ofFn,
      ports_list _ _ ld, hu.map right.valid, ← List.sum_append, ← List.map_append,
      List.take_append_drop]
  obtain ⟨L, Q, cl, pl, pq, ml⟩ := split_region s u t P hp
  obtain ⟨R, T, cr, pr, pt, mr⟩ := split_region u v t Q pq
  obtain ⟨X, Y, cx, cy, tt⟩ := st T O pt (by omega)
  obtain ⟨B, sub, mb⟩ := shift (z := z) hn lx hv.len (O ∪ Y)
  obtain ⟨C, cc, tb⟩ := hv.pini hd.secure (right.keep hu) ld room R B pr
  have := Finset.card_union_le O X
  obtain ⟨A, ca, ma, ta⟩ := su L (O ∪ X) pl (by omega)
  have tt' : Transfer base v t _ (pick vs B ∪ pick us (O ∪ X)) _ := tt.remove (by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Or.inl (Finset.mem_union_right _ hj)
    exact (mb j hj).imp (Finset.mem_union_left _) (fun e => ⟨0, by rw [e]; exact zv⟩))
  have tv := KS.join_pick tb tt' mr ku lu (O ∪ X) Finset.Subset.rfl
  have tr := KS.join_pick ta tv ml right ld (B ∪ C) (by rw [Finset.union_comm])
  refine ⟨A ∪ pick (xs.drop a) C ∪ pick xs Y, ?_, ?_, (tr.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  · have u : (pick (xs.drop a) C).card ≤ R.card := Finset.card_image_le.trans cc
    have v : (pick xs Y).card ≤ T.card := Finset.card_image_le.trans cy
    have := Finset.card_union_le A (pick (xs.drop a) C)
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (Finset.mem_union.mp hj).elim (fun h => List.mem_of_mem_take (ma j h))
        (fun h => List.mem_of_mem_drop (pick_mem ld h))
    exact pick_mem lx hj
  · rw [pick_union] at sub
    rw [pick_union]
    intro j hj
    have := @sub j
    simp only [Finset.mem_union] at hj this ⊢
    tauto

end Masking.PINIConv.Direct
