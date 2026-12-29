/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Arithmetic

/-!
# Selection with a fresh sharing of the difference

The original sum and difference enter a share-wise XOR. A refresh of
the difference supplies both the sign mask and the last XOR. The refresh
simulator charges input shares only for probes inside the refresh.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv.KS PINIJoined

variable {k N n base : ℕ}

private theorem neg_transfer (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ ys t, xs.mapM Word.neg s = (ys, t) ∧ Step s t n 0 n ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x (i : Fin n), BCZ.read t ys x i = -BCZ.read s xs x i) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ A)) (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, hy, ly, vy, wy⟩ := run_mapGates s xs Word.neg 1 1
    (fun x j => -valAt s x j) (fun j x y => valAt s x j = valAt s y j) (by
      intro j hj u i d hu
      have hv := hx.valid j hj
      obtain ⟨v, ev, h, vv⟩ := run_emitL u .neg [j] rfl (by simp [Valid, hu.valid hv])
      have val (x) : valAt v x (N + u.size) = -valAt s x j := by
        rw [vv, ← hu.old x _ hv]
        rfl
      refine ⟨_, v, ev, h, h.last, val, fun w lo hi x y hxy => ?_⟩
      rw [h.size] at hi
      rw [show w = N + u.size by omega, val, val, hxy])
  have st : Step s t n 0 n := ht.cast (by simp [lx]) rfl (by simp [lx])
  have val (x) (i : Fin n) : BCZ.read t ys x i = -BCZ.read s xs x i := by
    have hi := i.isLt.trans_eq lx.symm
    have hi' := hi.trans_eq ly.symm
    have e := congrArg (fun l => l[i.val]?) (vy x)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at e
    rw [read_get _ _ _ _ hi', read_get _ _ _ _ hi]
    exact e
  have len := ly.trans lx
  refine ⟨ys, t, et, st, known_of_read hy len ?_, len, val, fun P O hP => ?_⟩
  · intro x y hxy i
    rw [val, val, hx.read lx (hxy.mono st)]
  have label (j : P) : ∃ i : Fin n, ∀ x y, BCZ.read s xs x i = BCZ.read s xs y i →
      valAt t x j.val = valAt t y j.val := by
    rcases region_cases st (hP j.val j.property) with ⟨lo, hi⟩ | ⟨u, _⟩
    · obtain ⟨a, ha, h⟩ := wy j.val lo hi
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      refine ⟨⟨i, hi.trans_eq lx⟩, fun x y e => h x y ?_⟩
      rwa [← read_get _ _ _ _ hi, ← read_get _ _ _ _ hi]
    · exact u.elim0
  choose index agree using label
  refine ⟨P.attach.image index, Finset.card_image_le.trans_eq Finset.card_attach,
    Transfer.deterministic st hr hx (fun _ hj => pick_mem lx hj) ?_ ?_⟩
  · intro j hj
    exact (Finset.mem_union.mp hj).elim (fun h => region_bound (hP j h) (by rw [st.rand]; exact hr))
      (fun h => hy j (pick_mem len h))
  intro x y hxy j hj
  rcases Finset.mem_union.mp hj with h | h
  · exact agree ⟨j, h⟩ x y (hxy _ (mem_pick (Finset.mem_union_right _
      (Finset.mem_image_of_mem index (Finset.mem_attach P ⟨j, h⟩)))))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    change BCZ.read t ys x i = BCZ.read t ys y i
    exact (val x i).trans ((congrArg Neg.neg (hxy _ (mem_pick (Finset.mem_union_left _ hi)))).trans
      (val y i).symm)

private theorem sign_transfer (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ ys t, signM xs s = (ys, t) ∧ Step s t (2 * n) 0 n ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x, total t ys x = signMask (total s xs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ A)) (P ∪ pick ys O) := by
  obtain ⟨bs, u, eu, hu, kb, lb, su⟩ := sim_unary (unary_shr (k - 1)) s xs hx lx hr
  obtain ⟨bs', u', eu', _, _, _, vb, _⟩ := run_unary (unary_shr (k - 1)) s xs hx.valid lx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eu.symm.trans eu')
  obtain ⟨ys, t, et, ht, ky, ly, vy, st⟩ := neg_transfer u bs kb lb (by rw [hu.rand]; exact hr)
  refine ⟨ys, t, (bind_run eu).trans et, (hu.trans ht).cast (by omega) rfl (by omega),
    ky, ly, fun x => ?_, fun P O hP => ?_⟩
  · rw [total_read t ys ly, total_read s xs lx, ← xorSum_linear signMask_linear]
    exact congrArg xorSum (funext fun i => (vy x i).trans (congrArg Neg.neg (vb x i)))
  obtain ⟨L, R, c, hl, hR, cover⟩ := split_region s u t P hP
  obtain ⟨A, ca, ta⟩ := st R O hR
  obtain ⟨B, cb, tb⟩ := su L (O ∪ A) hl
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [← Finset.union_assoc]
  exact PINIConv.KS.join tb ta cover Finset.Subset.rfl

/-- For probes `P` inside the selection and output requests `O` with
`P.card + O.card < n`, the same `P.card` index budget covers the sum and difference. -/
theorem select_transfer (s : Word.State k N) (ss ds : List WireId)
    (hs : Known base s ss) (hd : Known base s ds) (ls : ss.length = n) (ld : ds.length = n)
    (hr : base + s.nextRand + selectRand n ≤ N) :
    ∃ zs t, selectM base ss ds s = (zs, t) ∧
      Step s t (4 * n + n * (n - 1) + iswGates n) (selectRand n) (n + n * n) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = if (total s ds x).msb then total s ss x else total s ds x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (selectRand n) (pick ss A ∪ pick ds A) (P ∪ pick zs O) := by
  unfold selectRand at *
  obtain ⟨delta, u, eu, hu, ku, lu, vu, su⟩ := part_xor s ss ds hs hd ls ld (by omega)
  obtain ⟨fresh, v, ev, hv, kv, lv, vv, sv⟩ :=
    rowRefresh_transfer u ds (hd.keep hu) ld (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨mask, w, ew, hw, kw, lw, vw, sw⟩ :=
    sign_transfer v fresh kv lv (by rw [huv.rand]; omega)
  have hvw := hv.trans hw
  obtain ⟨prod, r, er, hr', kr, lr, vr, sr⟩ :=
    part_isw w mask delta kw (ku.keep hvw) lw lu (by rw [(hu.trans hvw).rand]; omega)
  have hwr := hw.trans hr'
  obtain ⟨zs, t, et, ht, kt, lt, vt, st⟩ :=
    part_xor r fresh prod (kv.keep hwr) kr lv lr (by rw [(huv.trans hwr).rand]; omega)
  refine ⟨zs, t, (bind_run eu).trans ((bind_run ev).trans ((bind_run ew).trans
    ((bind_run er).trans et))), ((huv.trans hwr).trans ht).cast (by omega) (by omega)
    (by omega), kt, lt, fun x => ?_, fun P O hP hc => ?_⟩
  · rw [vt, total_keep hwr kv.valid, vr, total_keep hvw ku.valid, vw, vv, total_keep hu hd.valid,
      vu, select_eq]
  obtain ⟨P₁, Q₁, c₁, h₁, q₁, m₁⟩ := split_region s u t P hP
  obtain ⟨P₂, Q₂, c₂, h₂, q₂, m₂⟩ := split_region u v t Q₁ q₁
  obtain ⟨P₃, Q₃, c₃, h₃, q₃, m₃⟩ := split_region v w t Q₂ q₂
  obtain ⟨P₄, P₅, c₄, h₄, h₅, m₄⟩ := split_region w r t Q₃ q₃
  obtain ⟨D, cD, t₅⟩ := st P₅ O h₅
  have := Finset.card_union_le O D
  obtain ⟨X, Y, cX, cY, t₄⟩ := sr P₄ (O ∪ D) h₄ (by omega)
  obtain ⟨A, cA, t₃⟩ := sw P₃ X h₃
  have := Finset.card_union_le X A
  have := Finset.card_union_le (X ∪ A) (O ∪ D)
  obtain ⟨B, cB, t₂⟩ := sv P₂ (X ∪ A ∪ (O ∪ D)) h₂ (by omega)
  obtain ⟨L, cL, t₁⟩ := su P₁ Y h₁
  have last := join_pick t₄ t₅ m₄ (kv.keep hw) lv (O ∪ D) (by rw [Finset.union_comm])
  have masks := join_keep t₃ last m₃ (pick delta Y ∪ pick fresh (O ∪ D))
    ((ku.keep hv).append kv) (fun j hj => (Finset.mem_union.mp hj).elim
      (fun h => List.mem_append_left _ (pick_mem lu h))
      (fun h => List.mem_append_right _ (pick_mem lv h))) (by rw [Finset.union_assoc])
  have refreshed := join_pick t₂ masks m₂ ku lu Y (by
    rw [pick_union fresh (X ∪ A), Finset.union_comm (pick delta Y), Finset.union_assoc])
  have tr := join_pick t₁ refreshed m₁ hd ld B (by rw [Finset.union_comm])
  have := Finset.card_union_le Y L
  refine ⟨Y ∪ L ∪ B, (Finset.card_union_le _ _).trans (by omega),
    (tr.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  rw [pick_union ss (Y ∪ L), pick_union ds (Y ∪ L)]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

end Masking.PINIModQ
