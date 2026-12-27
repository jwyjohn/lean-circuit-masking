/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Values

/-!
# The conversion of Coron (CHES 2017): the function `Ψ` on shares and the additive grouping

* `Masking.Coron.run_psiShares`: the shares of `Ψ(a, y₁ ⊕ … ⊕ y_n)`.
* `Masking.Coron.run_group`: the additive grouping of two lists of shares.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word BCZ

variable {k N base n : ℕ}

/-! ### The function `Ψ` on a list of shares -/

/-- Each gate of a map belongs to one element of the list. -/
private theorem mapM_gates {α : Type} (s : Word.State k N) (xs : List α)
    (f : α → BuildM (wordSignature k) N WireId) (g d : ℕ)
    (G : α → ((Fin N → BitVec k) → BitVec k) → Prop)
    (hf : ∀ a ∈ xs, ∀ (u : Word.State k N) i j, Step s u i 0 j →
      ∃ b t, f a u = (b, t) ∧ Step u t g 0 d ∧
        ∀ l, N + u.size ≤ l → l < N + t.size → G a (fun x => valAt t x l)) :
    ∃ ys t i j, xs.mapM f s = (ys, t) ∧ Step s t i 0 j ∧
      ∀ l, N + s.size ≤ l → l < N + t.size → ∃ a ∈ xs, G a (fun x => valAt t x l) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨[], s, 0, 0, rfl, Step.refl s, fun _ h h' => False.elim (Nat.not_lt_of_ge h h')⟩
  | cons a xs ih =>
    obtain ⟨b, u, eu, hu, gu⟩ := hf a (by simp) s 0 0 (.refl _)
    obtain ⟨ys, t, i, j, et, ht, gt⟩ :=
      ih u (fun a ha w i j hw => hf a (by simp [ha]) w _ _ (hu.trans hw))
    refine ⟨b :: ys, t, g + i, d + j, ?_, hu.trans ht, fun l hl hl' => ?_⟩
    · simp only [List.mapM_cons, BuildM.bind_apply, eu, et, BuildM.pure_apply]
    · by_cases h : l < N + u.size
      · refine ⟨a, by simp, ?_⟩
        have e : (fun x => valAt t x l) = fun x => valAt u x l := funext fun x => ht.old x l h
        rw [e]
        exact gu l hl h
      · obtain ⟨c, hc, h'⟩ := gt l (by omega) hl'
        exact ⟨c, by simp [hc], h'⟩

private theorem psi_gates (s t : Word.State k N) (a : WireId) (ys ps : List WireId)
    (ha : a < N + s.size) (hy : Valid s ys) (et : ys.mapM (Word.psi a) s = (ps,t)) :
    ∀ j, N + s.size ≤ j → j < N + t.size → ∃ b ∈ ys, ∀ x y,
      valAt s x a = valAt s y a → valAt s x b = valAt s y b → valAt t x j = valAt t y j := by
  obtain ⟨qs, u, _, _, eu, _, gate⟩ := mapM_gates s ys (Word.psi a) 2 1
    (fun b f => ∀ x y, valAt s x a = valAt s y a → valAt s x b = valAt s y b → f x = f y) (by
      intro b h t i j ht
      have hb := ht.valid (hy b h)
      obtain ⟨u, eu, hu, vu⟩ := run_xor t (ht.valid ha) hb
      obtain ⟨v, ev, hv, vv⟩ := run_sub u hu.last (hu.valid hb)
      refine ⟨N + u.size, v, ?_, hu.trans hv, fun l hl hl' x y hx hy' => ?_⟩
      · simp only [Word.psi, BuildM.bind_apply, eu, ev]
      have hx' : valAt t x a = valAt t y a := by
        rw [ht.old _ _ ha, ht.old _ _ ha, hx]
      have hy'' : valAt t x b = valAt t y b := by
        rw [ht.old _ _ (hy b h), ht.old _ _ (hy b h), hy']
      rw [hv.size, hu.size] at hl'
      change valAt v x l = valAt v y l
      rcases (show l = N + t.size ∨ l = N + u.size by rw [hu.size]; omega) with rfl | rfl
      · rw [hv.old x _ hu.last, hv.old y _ hu.last, vu, vu, hx', hy'']
      · rw [vv, vv, vu, vu, hu.old x _ hb, hu.old y _ hb, hx', hy''])
  have e : u = t := congrArg Prod.snd (eu.symm.trans et)
  subst u
  exact gate

/-- Run the function `Ψ` on `n` shares. -/
theorem run_psiShares (s : Word.State k N) (a : WireId) (ys : List WireId)
    (ha : a < N + s.size) (hy : Valid s ys) (hl : ys.length = n) (hn : 0 < n) :
    ∃ zs t, psiSharesM a ys s = (zs,t) ∧
      Step s t (2 * n + if n % 2 = 0 then 1 else 0) 0 n ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = goubinPhi (valAt s x a) (total s ys x)) ∧
      PsiTrace s t n a ys zs := by
  let v (x : Fin N → BitVec k) := goubinPhi (valAt s x a) ∘ valAt s x
  obtain ⟨ps, u, eu, hu, hp, lp, vu⟩ := run_mapM s ys (Word.psi a) 2 1 v (by
    intro b h t i j ht
    obtain ⟨w, ew, hw, vw⟩ := run_psi t (ht.valid ha) (ht.valid (hy b h))
    refine ⟨N + t.size + 1, w, ew, hw, by rw [hw.size]; exact Nat.lt_succ_self _, fun x => ?_⟩
    rw [vw, ht.old _ _ ha, ht.old _ _ (hy b h)]
    rfl)
  rw [hl, Nat.mul_comm n 2, Nat.mul_one] at hu
  rw [hl] at lp
  have gate (j) (hj : N + s.size ≤ j) (hj' : j < N + u.size) :
      ∃ i : Fin n, ∀ x y, valAt s x a = valAt s y a → read s ys x i = read s ys y i →
        valAt u x j = valAt u y j := by
    obtain ⟨b, hb, h⟩ := psi_gates s u a ys ps ha hy eu j hj hj'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [List.getElem_eq_getD 0] at h
    exact ⟨⟨i, hi.trans_eq hl⟩, h⟩
  have item (x) (i : Fin n) :
      read u ps x i = goubinPhi (valAt s x a) (read s ys x i) := by
    have e := congrArg (fun l => l[i.val]?) (vu x)
    have hi : i.val < ps.length := i.isLt.trans_eq lp.symm
    have hi' : i.val < ys.length := i.isLt.trans_eq hl.symm
    simpa [BCZ.read, v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      ← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hi')] using e
  cases ps with
  | nil => simp [← lp] at hn
  | cons p ps =>
    have eg : getWire (p :: ps) 0 u = (p, u) := BuildM.getWire_eq _ _ _ (by simp)
    have hv (x) : goubinPhi (valAt s x a) (total s ys x) =
        ((p :: ps).map (valAt u x)).foldr (· ^^^ ·) (if n % 2 = 0 then valAt s x a else 0) := by
      rw [total, goubinPhi_foldr_xor, List.length_map, hl, List.map_map, vu]
    by_cases he : n % 2 = 0
    · obtain ⟨t, et, ht, vt⟩ := run_xor u (hu.valid ha) (hp p (by simp))
      refine ⟨(N + u.size) :: ps, t, ?_, (hu.trans ht).cast (by simp [he]) rfl rfl,
        ?_, lp, fun x => ?_, ⟨?_, ?_⟩⟩
      · simp only [psiSharesM, hl, BuildM.bind_apply, BuildM.pure_apply, eu, eg, he, ↓reduceIte,
          et, List.drop_succ_cons, List.drop_zero]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ht.last
        · exact ht.valid (hp _ (by simp [hb]))
      · have hps : Valid u ps := fun b hb => hp b (by simp [hb])
        rw [hv, ite_eq_left he, foldr_xor _ (valAt s x a), total, List.map_cons, List.foldr_cons,
          vt, hu.old _ _ ha, ht.map hps, List.map_cons, List.foldr_cons]
        ac_rfl
      · intro x i
        rw [← item x i]
        by_cases hi : i.val = 0
        · rw [ite_eq_left ⟨he, hi⟩]
          simp only [BCZ.read, hi]
          exact (vt x).trans (by rw [hu.old _ _ ha]; rfl)
        · rw [ite_eq_right (fun h => hi h.2)]
          have e : ((N + u.size) :: ps).getD i.val 0 = (p :: ps).getD i.val 0 := by
            cases h : i.val with
            | zero => exact False.elim (hi h)
            | succ j => rfl
          unfold BCZ.read
          rw [e]
          apply ht.old
          rw [← List.getElem_eq_getD (h := i.isLt.trans_eq lp.symm)]
          exact hp.get _ _
      · intro j hj hj'
        by_cases hj'' : j < N + u.size
        · obtain ⟨i, hi⟩ := gate j hj hj''
          exact ⟨i, fun x y hx hy' => by rw [ht.old _ _ hj'', ht.old _ _ hj'', hi x y hx hy']⟩
        · have e : j = N + u.size := by rw [ht.size] at hj'; omega
          subst j
          let i : Fin n := ⟨0, hn⟩
          have ep (x) : valAt u x p = goubinPhi (valAt s x a) (read s ys x i) := item x i
          refine ⟨i, fun x y hx hy' => ?_⟩
          rw [vt, vt, hu.old _ _ ha, hu.old _ _ ha, ep, ep, hx, hy']
    · refine ⟨p :: ps, u, ?_, hu.cast (by simp [he]) rfl rfl, hp, lp, fun x => ?_,
        ⟨fun x i => ?_, gate⟩⟩
      · simp only [psiSharesM, hl, BuildM.bind_apply, BuildM.pure_apply, eu, eg, he, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero]
      · rw [hv, ite_eq_right he]
        rfl
      · rw [ite_eq_right (fun h => he h.1), item]

/-! ### The additive grouping -/

private theorem add_cover (s t : Word.State k N) (ps : List (WireId × WireId))
    (zs : List WireId) (h : ∀ p ∈ ps, p.1 < N + s.size ∧ p.2 < N + s.size)
    (et : ps.mapM (fun p => Word.add p.1 p.2) s = (zs,t)) :
    ∀ j, N + s.size ≤ j → j < N + t.size → j ∈ zs := by
  induction ps generalizing s zs with
  | nil =>
    have e : s = t := congrArg Prod.snd et
    subst t
    exact fun _ h h' => False.elim (Nat.not_lt_of_ge h h')
  | cons p ps ih =>
    obtain ⟨ha, hb⟩ := h p (by simp)
    obtain ⟨u, eu, hu, _⟩ := run_add s ha hb
    obtain ⟨ys, v, ev⟩ : ∃ ys v, ps.mapM (fun p => Word.add p.1 p.2) u = (ys,v) := ⟨_, _, rfl⟩
    simp only [List.mapM_cons, BuildM.bind_apply, BuildM.pure_apply, eu, ev] at et
    obtain ⟨rfl, rfl⟩ := et
    intro j hj hj'
    rcases hj.eq_or_lt with rfl | hj
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih u ys ?_ ev j (by rw [hu.size]; exact hj) hj')
      intro q hq
      have h' := h q (by simp [hq])
      exact ⟨hu.valid h'.1, hu.valid h'.2⟩

private theorem select_merge (s t : Word.State k N) (as bs zs : List WireId) (a b : WireId)
    (ha : a ∈ as) (hb : b ∈ bs) (ea : ∀ x, valAt t x a = valAt s x a)
    (eb : ∀ x, valAt t x b = valAt s x b)
    (hv : ∀ z ∈ zs, ∃ u ∈ as, ∃ v ∈ bs, ∀ x, valAt t x z = valAt s x u + valAt s x v)
    (D : Finset WireId) (hD : ∀ j ∈ D, j ∈ zs ++ [a, b]) : ∃ A B : Finset WireId,
    (∀ j ∈ A, j ∈ as) ∧ (∀ j ∈ B, j ∈ bs) ∧ A.card ≤ D.card ∧ B.card ≤ D.card ∧
    A.card + B.card ≤ D.card + zs.length ∧
    ∀ x y, (∀ j ∈ A ∪ B, valAt s x j = valAt s y j) → ∀ j ∈ D, valAt t x j = valAt t y j := by
  induction zs generalizing D with
  | nil =>
    refine ⟨D.filter (· = a), D.filter (· ≠ a), ?_, ?_, Finset.card_filter_le _ _,
      Finset.card_filter_le _ _, ?_, ?_⟩
    · intro j hj
      exact (Finset.mem_filter.mp hj).2.symm ▸ ha
    · intro j hj
      obtain ⟨hj, hne⟩ := Finset.mem_filter.mp hj
      have h : j = b := by simpa [hne] using hD j hj
      exact h.symm ▸ hb
    · exact (Finset.card_filter_add_card_filter_not (s := D) (p := (· = a))).le
    · intro x y he j hj
      by_cases h : j = a
      · subst j
        rw [ea, ea]
        exact he _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, rfl⟩))
      · have h' : j = b := by simpa [h] using hD j hj
        subst j
        rw [eb, eb]
        exact he _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩))
  | cons z zs ih =>
    obtain ⟨A, B, hA, hB, cA, cB, cAB, he⟩ :=
      ih (fun l hl => hv l (by simp [hl])) (D.erase z) (by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        exact (List.mem_cons.mp (hD j hj)).resolve_left hne)
    by_cases hz : z ∈ D
    · obtain ⟨u, hu, v, hv', eq⟩ := hv z (by simp)
      have hd := Finset.card_erase_add_one hz
      have ca := Finset.card_insert_le u A
      have cb := Finset.card_insert_le v B
      refine ⟨insert u A, insert v B, ?_, ?_, by omega, by omega,
        by rw [List.length_cons]; omega, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hu
        · exact hA j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hv'
        · exact hB j hj
      · intro x y h j hj
        by_cases e : j = z
        · subst j
          rw [eq, eq, h u (by simp), h v (by simp)]
        · exact he x y (fun l hl => h _ (Finset.union_subset_union
            (Finset.subset_insert _ _) (Finset.subset_insert _ _) hl)) _
              (Finset.mem_erase.mpr ⟨e,hj⟩)
    · rw [Finset.erase_eq_of_notMem hz] at cA cB cAB he
      exact ⟨A, B, hA, hB, cA, cB, cAB.trans (by simp), he⟩

/-- Run the additive grouping of two lists of `n + 1` shares. -/
theorem run_group (s : Word.State k N) (as bs : List WireId)
    (ha : Valid s as) (hb : Valid s bs) (la : as.length = n + 1) (lb : bs.length = n + 1) :
    ∃ ds t, groupM as bs s = (ds,t) ∧ Step s t n 0 n ∧ Valid t ds ∧ ds.length = n + 2 ∧
      (∀ x, (ds.map (valAt t x)).sum = (as.map (valAt s x)).sum + (bs.map (valAt s x)).sum) ∧
      MergeTrace s t n as bs ds := by
  let pairs := (as.take n).zip (bs.take n)
  have hp : pairs.length = n := by simp [pairs, la, lb]
  have h₁ : pairs.map Prod.fst = as.take n := List.map_fst_zip (by simp [la, lb])
  have h₂ : pairs.map Prod.snd = bs.take n := List.map_snd_zip (by simp [la, lb])
  have mem₁ (p) (h : p ∈ pairs) : p.1 ∈ as := List.mem_of_mem_take
    (show p.1 ∈ as.take n by rw [← h₁]; exact List.mem_map_of_mem h)
  have mem₂ (p) (h : p ∈ pairs) : p.2 ∈ bs := List.mem_of_mem_take
    (show p.2 ∈ bs.take n by rw [← h₂]; exact List.mem_map_of_mem h)
  let v (x : Fin N → BitVec k) (p : WireId × WireId) := valAt s x p.1 + valAt s x p.2
  obtain ⟨zs, t, et, ht, hz, lz, vt⟩ := run_mapM s pairs
    (fun p => Word.add p.1 p.2) 1 1 v (by
      intro p h u i j hu
      have ha' := ha p.1 (mem₁ p h)
      have hb' := hb p.2 (mem₂ p h)
      obtain ⟨w, ew, hw, vw⟩ := run_add u (hu.valid ha') (hu.valid hb')
      refine ⟨_, w, ew, hw, hw.last, fun x => ?_⟩
      rw [vw, hu.old _ _ ha', hu.old _ _ hb'])
  have ia : n < as.length := by omega
  have ib : n < bs.length := by omega
  refine ⟨zs ++ [as[n], bs[n]], t, ?_, by simpa [hp] using ht,
    ?_, by simp [lz, hp], fun x => ?_, ⟨?_, ?_⟩⟩
  · unfold pairs at et
    simp only [groupM, List.dropLast_eq_take, la, lb, Nat.add_sub_cancel, BuildM.bind_apply,
      BuildM.pure_apply, et, BuildM.getWire_eq _ _ _ ia, BuildM.getWire_eq _ _ _ ib]
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hz _ hd
    · simp at hd
      rcases hd with rfl | rfl
      · exact ht.valid (ha.get _ ia)
      · exact ht.valid (hb.get _ ib)
  · have sum_end (l : List WireId) (hl : l.length = n + 1) :
        (l.map (valAt s x)).sum =
          ((l.take n).map (valAt s x)).sum + valAt s x l[n] := by
      have e : l.take n ++ [l[n]] = l :=
        (List.take_append_getElem (by omega)).trans (List.take_of_length_le hl.le)
      simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        using congrArg (fun z => (z.map (valAt s x)).sum) e.symm
    have es : (zs.map (valAt t x)).sum =
        ((as.take n).map (valAt s x)).sum + ((bs.take n).map (valAt s x)).sum := by
      rw [vt, ← h₁, ← h₂, List.map_map, List.map_map]
      exact List.sum_map_add
    rw [List.map_append, List.sum_append, es, sum_end as la, sum_end bs lb]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ht.old _ _ (ha.get _ ia), ht.old _ _ (hb.get _ ib)]
    ac_rfl
  · intro j hj hj'
    exact List.mem_append_left _ (add_cover s t pairs zs
      (fun p h => ⟨ha _ (mem₁ p h), hb _ (mem₂ p h)⟩) et j hj hj')
  · have hv : ∀ z ∈ zs, ∃ u ∈ as, ∃ w ∈ bs, ∀ x, valAt t x z = valAt s x u + valAt s x w := by
      intro z h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have hi' := hi.trans_eq lz
      have hm := List.getElem_mem hi'
      refine ⟨_, mem₁ _ hm, _, mem₂ _ hm, fun x => ?_⟩
      have e := congrArg (fun l => l[i]?) (vt x)
      simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', v] using e
    have h := select_merge s t as bs zs as[n] bs[n] (List.getElem_mem ia) (List.getElem_mem ib)
      (fun x => ht.old _ _ (ha.get _ ia)) (fun x => ht.old _ _ (hb.get _ ib)) hv
    rw [lz, hp] at h
    exact h

end Masking.Coron
