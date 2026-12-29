/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectFold

/-!
# Matching the arithmetic masks with the shorter fold

The compact adder refreshes the mask operand. For strictly fewer than
the share count in probes and output requests, only internal probes
can fix masks. A free coordinate can match the masked total whenever
the observation includes a fold probe or the first output.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Word BCZ Coron CGV B2A PINIModQ

variable {k N base n g r l : ℕ} {s u w t : Word.State k N}
  {xs rs ns ys : List WireId} {z a : WireId}

/-- Convert the n random masks and add their sum to n + 1 Boolean shares. -/
theorem run_addMasks (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n + 1) (kr : Known base s rs) (lr : rs.length = n)
    (hr : base + s.nextRand + sumWords n k ≤ N) :
    ∃ ys t l, addMasks base z n rs xs s = (ys, t) ∧
      Step s t (piniRecA2BGates n k + (n + 1) * n + prefixGates (n + 1) k) (sumWords n k) l ∧
      Rec.MaskSum base (n + 1) (sumWords n k) s t rs xs ys := by
  have child : Child (piniRecA2B n k) := (Core.spec (dense_sound k) n).2.2
  unfold sumWords words at hr
  obtain ⟨ms, u, _, eu, hu, ku, lu, vu, su⟩ := run_first child (show n ≤ n + 1 by omega)
    hz vz kr lr (by rw [piniRecA2B_randCount]; omega)
  obtain ⟨ys, t, et, ht, kt, lt, vt, st⟩ :=
    prefix_transfer u ms xs ku (hx.keep hu) lu lx (by rw [hu.rand, piniRecA2B_randCount]; omega)
  refine ⟨ys, t, _, (bind_run eu).trans et, (hu.trans ht).cast
    (by rw [piniRecA2B_size, Nat.add_sub_cancel]) (by rw [sumWords, words, piniRecA2B_randCount,
      Nat.add_assoc]) rfl, kt, lt, fun x => ?_, fun P O hp hc => ?_⟩
  · rw [vt, vu, total_keep hu hx.valid, add_comm]
  obtain ⟨Q, R, cr, hq, hr', cover⟩ := split_region s u t P hp
  obtain ⟨X, Y, cx, cy, tt⟩ := st R O hr' (by omega)
  have := Finset.card_union_le O X
  obtain ⟨A, ca, ma, ta⟩ := su Q (O ∪ X) hq (by omega)
  have h := KS.join_pick ta tt cover hx lx (O ∪ Y) Finset.Subset.rfl
  refine ⟨O ∪ Y, A, (Finset.card_union_le _ _).trans (by omega), by omega, ma,
    (h.mono (by rw [Finset.union_comm]) Finset.Subset.rfl).cast ?_⟩
  rw [sumWords, words, piniRecA2B_randCount, Nat.add_assoc]

/-- The requested tail positions exclude index zero. -/
theorem tail_requests (O : Finset (Fin (n + 1))) :
    ∃ T : Finset (Fin n), (∀ i, i.succ ∈ O → i ∈ T) ∧ T.card ≤ O.card ∧
      (0 ∈ O → T.card < O.card) := by
  let T := Finset.univ.filter (fun i : Fin n => i.succ ∈ O)
  have h : T.card ≤ (O.erase 0).card := by
    rw [← Finset.card_image_of_injective _ (Fin.succ_injective n)]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, (Finset.mem_filter.mp hi).2⟩
  exact ⟨T, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
    h.trans Finset.card_erase_le, fun ho => h.trans_lt (Finset.card_erase_lt_of_mem ho)⟩

/-- A masked sum and any fold with a simulation given the total suffice for SNI. -/
theorem finish {f b : ℕ} (h : Rec.MaskSum base (n + 1) r u w rs xs ys)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (hu : Step s u n n n) (tr : Masks base n s u rs ns) (hn : Valid u ns) (ln : ns.length = n)
    (hw : Step u w g r l) (room : base + w.nextRand + f ≤ N)
    (ht : Step w t b f 0) (ha : a < N + t.size) (va : ∀ x, valAt t x a = total w ys x)
    (hs : GivenTotal base (n + 1) f w t ys) :
    Rec.Strong base (n + 1) (n + r + f) s t xs (a :: ns) := by
  intro P O hp hc
  obtain ⟨P₁, R, c₁, h₁, hR, split₁⟩ := split_region s u t P hp
  obtain ⟨P₂, P₃, c₂, h₂, h₃, split₂⟩ := split_region u w t R hR
  obtain ⟨S, cs, sim⟩ := hs P₃ h₃
  obtain ⟨C, D, cc, cd, sub, H⟩ := h.sim P₂ S h₂ (by omega)
  obtain ⟨T, mem, ct, ct'⟩ := tail_requests O
  let J := P₁ ∪ D ∪ pick ns T
  have cover (j) (hj : j ∈ J) : Region base s u j ∨ j ∈ rs ∨ j ∈ ns := by
    rcases Finset.mem_union.mp hj with hm | hm
    · exact (Finset.mem_union.mp hm).elim (fun e => Or.inl (h₁ j e))
        (fun e => Or.inr (Or.inl (sub j e)))
    exact Or.inr (Or.inr (pick_mem ln hm))
  have free : P₃.Nonempty ∨ 0 ∈ O → J.card < n := by
    have cJ : J.card ≤ P₁.card + D.card + T.card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    rintro (h₀ | h₀)
    · have := Finset.card_pos.mpr h₀
      omega
    · have := ct' h₀
      omega
  have rt : base + t.nextRand ≤ N := by rw [ht.rand]; omega
  refine ⟨pick xs C, Finset.card_image_le.trans (by omega), fun _ hj => pick_mem lx hj,
    ⟨_, _, (hu.trans hw).trans ht⟩, rt, ?_, fun p q hpq => ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hi | hi
    · exact region_bound (hp j hi) rt
    have hm := pick_mem (show (a :: ns).length = n + 1 by simp [ln]) hi
    exact (List.mem_cons.mp hm).elim (fun e => e.symm ▸ ha) ((hw.trans ht).keep hn j)
  have middle := (couple_masks tr hu hx lx J cover _ free C hpq).seq
    (l := r) (T := fun x y => ∀ j ∈ P₂ ∪ pick ys S, valAt w x j = valAt w y j)
    hu.rand (by rw [hw.rand] at room; omega) (fun x y e => H.solve x y fun j hj =>
      (Finset.mem_union.mp hj).elim (e.2.1 j) (fun hi => e.1 j
        (Finset.mem_union_left _ (Finset.mem_union_right _ hi))))
  have coupled := middle.seq (T := fun x y => ∀ j ∈ P₃, valAt t x j = valAt t y j)
    (hu.trans hw).rand room (by
      intro x y e
      rcases Finset.eq_empty_or_nonempty P₃ with he | hp'
      · exact ⟨Equiv.refl _, by simp [he]⟩
      obtain ⟨d, hd⟩ := sim (ports _ w ys x) (ports _ w ys y) ⟨by
        rw [← total_eq _ _ h.len, ← total_eq _ _ h.len, h.val, h.val]
        exact e.1.2.2 (Or.inl hp'), fun i hi => e.2 _ (Finset.mem_union_right _ (mem_pick hi))⟩
      exact ⟨d, fun x' y' hx' hy' =>
        hd x' y' (funext (h.known.read h.len hx')) (funext (h.known.read h.len hy'))⟩)
  obtain ⟨d, hd⟩ := coupled
  refine ⟨d, fun x y hx' hy' hm j hj => ?_⟩
  have e := hd x y hx' hy' hm
  have keep (i) (hi : i ∈ J) (v : i < N + u.size) : valAt t x i = valAt t y i := by
    rw [(hw.trans ht).old _ _ v, (hw.trans ht).old _ _ v]
    exact e.1.1.1 i hi
  rcases Finset.mem_union.mp hj with hi | hi
  · rcases split₁ j hi with hq | hq
    · exact keep j (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
        (region_bound (h₁ j hq) (by rw [hw.rand] at room; omega))
    rcases split₂ j hq with hr | hr
    · have v := H.valid j (Finset.mem_union_left _ hr)
      rw [ht.old _ _ v, ht.old _ _ v]
      exact e.1.2 j (Finset.mem_union_left _ hr)
    · exact e.2 j hr
  obtain ⟨i, ho, rfl⟩ := Finset.mem_image.mp hi
  cases i using Fin.cases with
  | zero =>
    change valAt t x a = valAt t y a
    rw [va, va, h.val, h.val]
    exact e.1.1.2.2 (Or.inr ho)
  | succ i =>
    exact keep _ (Finset.mem_union_right _ (mem_pick (mem i ho))) (read_valid hn ln i)

end Masking.PINIConv.Direct
