/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2ACoupling
public import Masking.Explore.PINIConv.B2ARecombine

/-!
# Strong noninterference of the Boolean to arithmetic fold

For `d + 1` shares, take local probes `P` and output requests `O` with
`P.card + O.card ≤ d`. The addition simulator requests at most one mask
per internal probe. Each tail output requests one mask and no input shares.
A probe in the recombination or a request for output zero therefore leaves
a mask free. Its translation matches the total of the accumulator.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace B2A

variable {k N base n r l : ℕ} {s u w t : Word.State k N} {rs ns xs ys : List WireId}
  {C S : Finset (Fin (n + 1))} {D J Q P : Finset WireId} {a b : Words N k}

private theorem through_fold (tr : Masks base n s u rs ns) (hu : Step s u n n n)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (vy : ∀ x, total w ys x = total u xs x + (rs.map (valAt u x)).sum)
    (hJ : ∀ j ∈ J, Region base s u j ∨ j ∈ rs ∨ j ∈ ns)
    (want : Prop) (hc : want → J.card < n) (hD : D ⊆ J)
    (H : Transfer base u w r (pick xs C ∪ D) (Q ∪ pick ys S))
    (hab : ∀ j ∈ pick xs C, valAt s a j = valAt s b j) :
    Couple base s (n + r) a b (fun x y =>
      (∀ j ∈ J, valAt u x j = valAt u y j) ∧
      (∀ j ∈ Q, valAt w x j = valAt w y j) ∧
      (want → total w ys x = total w ys y) ∧
      ∀ i ∈ S, ports (n + 1) w ys x i = ports (n + 1) w ys y i) := by
  have m := couple_masks tr hu hx lx J hJ want hc C hab
  obtain ⟨_, _, hw⟩ := H.step
  have room := H.room
  rw [hw.rand] at room
  have h := m.seq (l := r) (T := fun x y => ∀ j ∈ Q ∪ pick ys S, valAt w x j = valAt w y j)
    hu.rand (by omega) (fun x y e => H.solve x y fun j hj =>
      (Finset.mem_union.mp hj).elim (e.2.1 j) (fun hi => e.1 j (hD hi)))
  refine h.imp fun x y e => ⟨e.1.1, fun j hj => e.2 j (Finset.mem_union_left _ hj),
    fun hwant => ?_, fun i hi => e.2 _ (Finset.mem_union_right _ (mem_pick hi))⟩
  rw [vy, vy]
  exact e.1.2.2 hwant

private theorem through_recombine (ky : Known base w ys) (ly : ys.length = n + 1)
    (sim : Sim (n + 1) l base
      (fun p q => (P.Nonempty → xorSum p = xorSum q) ∧ ∀ i ∈ S, p i = q i) w t ys P)
    (hv : P.Nonempty → total w ys a = total w ys b)
    (hi : ∀ i ∈ S, ports (n + 1) w ys a i = ports (n + 1) w ys b i) :
    Couple base w l a b (fun x y => ∀ j ∈ P, valAt t x j = valAt t y j) := by
  obtain ⟨d, hd⟩ := sim (ports _ w ys a) (ports _ w ys b)
    ⟨fun hp => by rw [← total_eq _ _ ly, ← total_eq _ _ ly]; exact hv hp, hi⟩
  exact ⟨d, fun x y hx hy => hd x y (funext (ky.read ly hx)) (funext (ky.read ly hy))⟩

private theorem tail_card (O : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin n => i.succ ∈ O).card ≤ (O.erase 0).card := by
  rw [← Finset.card_image_of_injective _ (Fin.succ_injective n)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, (Finset.mem_filter.mp hi).2⟩

/-- Transfer local probes `P` and output requests `O` through the fold of
`n + 1` shares when `P.card + O.card ≤ n`. Only probes consume the input budget. -/
theorem sim_run {z : WireId} {ds : List WireId}
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + ksB2ARand (n + 1) k ≤ N)
    (he : ksB2AM base z n (ksB2ALayers (n + 1)) xs s = (ds, t))
    (P : Finset WireId) (O : Finset (Fin (n + 1))) (hp : ∀ j ∈ P, Region base s t j)
    (hc : P.card + O.card ≤ n) :
    ∃ A : Finset WireId, A.card ≤ P.card ∧ (∀ j ∈ A, j ∈ xs) ∧
      Transfer base s t (ksB2ARand (n + 1) k) A (P ∪ pick ds O) := by
  rw [ksB2ARand, ksCgvRand, Nat.add_sub_cancel] at hr ⊢
  obtain ⟨rs, ns, v, u, ev, eu, hu, kr, lr, hn, ln, tr⟩ :=
    run_masks (base := base) (n := n) s hz vz (by omega)
  obtain ⟨ys, w, ew, hw, ky, ly, vy, fold⟩ :=
    KS.add_masks u rs xs (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
      kr (hx.keep hu) lr lx (by rw [hu.rand]; omega)
  have room : base + w.nextRand + ksB2ALayers (n + 1) * n ≤ N := by
    rw [hw.rand, hu.rand]
    omega
  obtain ⟨a, t', et, ht, ha, va⟩ :=
    run_recombine (ksB2ALayers (n + 1)) w ys ky.valid ly room
  have ed : (ds, t) = (a :: ns, t') :=
    he.symm.trans ((bind_run ev).trans ((bind_run eu).trans ((bind_run ew).trans (bind_run et))))
  obtain ⟨ed₁, ed₂⟩ := Prod.mk.inj ed
  subst ds t
  obtain ⟨P₁, R, c₁, h₁, hR, split₁⟩ := split_region s u t' P hp
  obtain ⟨P₂, P₃, c₂, h₂, h₃, split₂⟩ := split_region u w t' R hR
  obtain ⟨S, cS, sim⟩ := sim_recombine ky.valid ly room et P₃ h₃ (by omega)
  obtain ⟨C, D, cC, cD, subD, H⟩ := fold P₂ S h₂ (by omega)
  let O' := Finset.univ.filter fun i : Fin n => i.succ ∈ O
  let J := P₁ ∪ D ∪ pick ns O'
  have hJ (j) (hj : j ∈ J) : Region base s u j ∨ j ∈ rs ∨ j ∈ ns := by
    rcases Finset.mem_union.mp hj with h | h
    · exact (Finset.mem_union.mp h).elim (fun h => Or.inl (h₁ j h))
        (fun h => Or.inr (Or.inl (subD j h)))
    · exact Or.inr (Or.inr (pick_mem ln h))
  have hD : D ⊆ J := fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have space : P₃.Nonempty ∨ 0 ∈ O → J.card < n := by
    have j₁ := Finset.card_union_le P₁ D
    have j₂ : J.card ≤ (P₁ ∪ D).card + (pick ns O').card := Finset.card_union_le _ _
    have cO : (pick ns O').card ≤ (O.erase 0).card :=
      Finset.card_image_le.trans (tail_card O)
    rintro (h | h)
    · have := Finset.card_pos.mpr h
      have : (O.erase 0).card ≤ O.card := Finset.card_erase_le
      omega
    · have := Finset.card_erase_add_one h
      omega
  have rt : base + t'.nextRand ≤ N := by rw [ht.rand]; omega
  refine ⟨pick xs C, Finset.card_image_le.trans (by omega), fun _ hj => pick_mem lx hj,
    ⟨_, _, (hu.trans hw).trans ht⟩, rt, ?_, fun p q hab => ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact region_bound (hp j h) rt
    · have hmem := pick_mem (show (a :: ns).length = n + 1 by simp [ln]) h
      exact (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ ha) ((hw.trans ht).keep hn j)
  have first := through_fold tr hu hx lx vy hJ _ space hD H hab
  obtain ⟨d, hd⟩ := first.seq (hu.trans hw).rand room (fun _ _ e =>
    through_recombine ky ly sim (fun h => e.2.2.1 (Or.inl h)) e.2.2.2)
  refine ⟨d, fun x y hx hy hm j hj => ?_⟩
  have e := hd x y hx hy hm
  have keep (i) (hi : i ∈ J) (hv : i < N + u.size) : valAt t' x i = valAt t' y i := by
    rw [(hw.trans ht).old _ _ hv, (hw.trans ht).old _ _ hv]
    exact e.1.1 i hi
  rcases Finset.mem_union.mp hj with h | h
  · rcases split₁ j h with h | h
    · exact keep j (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        (region_bound (h₁ j h) (by rw [hu.rand]; omega))
    rcases split₂ j h with h | h
    · have hv := H.valid j (Finset.mem_union_left _ h)
      rw [ht.old _ _ hv, ht.old _ _ hv]
      exact e.1.2.1 j h
    · exact e.2 j h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  cases i using Fin.cases with
  | zero => exact (va x).trans ((e.1.2.2.1 (Or.inr hi)).trans (va y).symm)
  | succ i =>
    have his : i ∈ O' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact keep _ (Finset.mem_union_right _ (mem_pick his)) (read_valid hn ln i)

end B2A

/-- The conversion has SNI at order `n - 1` for every share count and word width. -/
theorem ksB2A_isSNI (n k : ℕ) :
    IsSNI ((ksB2A n k).toGadget (wordInterp k)) (n - 1) := by
  cases n with
  | zero => exact isSNI_zero _
  | succ n =>
    let s := BuildState.empty (wordSignature k) (1 * (n + 1) + ksB2ARand (n + 1) k)
    obtain ⟨u, eu, hu, vu⟩ := run_const s 0
    have ur : u.nextRand = 0 := hu.rand
    have hx := known_shares u 0 (by decide)
    have lx : (shareIds (n + 1) 0).length = n + 1 := by simp [shareIds]
    have hr : randId 1 (n + 1) 0 + u.nextRand + ksB2ARand (n + 1) k ≤
        1 * (n + 1) + ksB2ARand (n + 1) k := by rw [ur]; exact le_rfl
    obtain ⟨ds, t, et, ht, _, ld, _⟩ := B2A.run u _ hu.last vu hx lx hr
    have he : (ksB2ABody (n + 1) k).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
    intro P O hP
    obtain ⟨raw, Q, hc, hQ, obs⟩ :=
      secure_top (ksB2ABody (n + 1) k) u t ds he ld hu.size ur vu ht P
    replace hc : raw.card + Q.card ≤ P.card := hc
    have cO : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
    obtain ⟨D, cD, hD, h⟩ := B2A.sim_run hu.last vu hx lx hr et Q (O.image Prod.snd) hQ (by omega)
    refine ⟨fun i => CGV.sharesIn (n + 1) i (raw ∪ D), fun i => ?_, fun x y hxy => ?_⟩
    · have := Finset.card_union_le raw D
      exact (card_sharesIn (n + 1) i (raw ∪ D)).trans (by omega)
    have share (i : Fin 1) (j : Fin (n + 1)) (hj : shareId (n + 1) i j ∈ raw ∪ D) :
        x i j = y i j := hxy i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    refine obs O D h x y (fun i j hj => share i j (Finset.mem_union_left _ hj)) fun j hj => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hj)
    have e := share 0 ⟨l, List.mem_range.mp hl⟩ (Finset.mem_union_right _ hj)
    exact (Word.valAt_share u x _ 0 ⟨l, List.mem_range.mp hl⟩).trans
      (e.trans (Word.valAt_share u y _ 0 ⟨l, List.mem_range.mp hl⟩).symm)

/-- The conversion has NI at order `n - 1`. -/
theorem ksB2A_isNI (n k : ℕ) :
    IsNI ((ksB2A n k).toGadget (wordInterp k)) (n - 1) :=
  (ksB2A_isSNI n k).isNI

/-- The conversion has PINI at every order. -/
theorem ksB2A_isPINI (n k t : ℕ) :
    IsPINI ((ksB2A n k).toGadget (wordInterp k)) t :=
  (ksB2A_isSNI n k).isPINI_each_order t

/-- The conversion protects Boolean inputs with `n + 1` shares against `n` probes. -/
theorem ksB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((ksB2A (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (ksB2A_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- For a positive share count and each fixed input, the output is uniform
on the arithmetic sharings. At zero shares the fixed input and the output
sharing of its XOR are both unique. -/
theorem ksB2A_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (ksB2A n k).randCount → BitVec k =>
      (⟨((ksB2A n k).toGadget (wordInterp k)).output x ρ 0, ksB2A_implements n k x ρ 0⟩ :
        (addEncoding n (BitVec k)).Sharing (xorSum (x 0))) :=
  (ksB2A_isSNI n k).isUniform_output (ksB2A_implements n k)
    (addEncoding_isCancellative n (BitVec k)) 0 hn (fun s => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨y, hy⟩ := xorEncoding_isSurjective m k s
      exact ⟨fun _ => y, hy⟩) x

end Masking.PINIConv
