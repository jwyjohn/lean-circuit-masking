/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Prefix

/-!
# Separate input indices for the prefix circuit

The loop has two outputs. The proof counts requests for propagate and
generate indices separately. Regional probes must satisfy both strict
bounds `P.card + U.card < n` and `P.card + V.card < n`.
The last generate update requests propagate
shares only for internal probes. The final XOR also requests the initial
propagate shares at the selected output positions.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS

variable {k N base n : ℕ} {z o : WireId}

/-- For regional probes with `P.card + U.card < n` and `P.card + V.card < n`,
the propagate and generate input requests fit their respective budgets. -/
theorem ksLoop_transfer (m d : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) ≤ N) :
    ∃ as bs t, ksLoopM base z o m d ps gs s = ((as, bs), t) ∧
      Step s t (m * (3 * iswGates n + 3 * n)) (m * (3 * (n * (n - 1) / 2)))
        (m * (3 * (n * n))) ∧ Known base t as ∧ Known base t bs ∧
      as.length = n ∧ bs.length = n ∧
      ∀ (P : Finset WireId) (U V : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + U.card < n → P.card + V.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card + U.card ∧ Y.card ≤ P.card + V.card ∧
          Transfer base s t (m * (3 * (n * (n - 1) / 2)))
            (pick ps X ∪ pick gs Y) (P ∪ (pick as U ∪ pick bs V)) := by
  induction m generalizing d s ps gs with
  | zero =>
    refine ⟨ps, gs, s, rfl, by simpa using Step.refl s, hp, hg, lp, lg,
      fun P U V hP _ _ => ⟨U, V, by omega, by omega, ?_⟩⟩
    rw [region_empty hP, Finset.empty_union, Nat.zero_mul]
    exact Transfer.refl (hp.append hg) (by omega) fun j hj =>
      (Finset.mem_union.mp hj).elim
        (fun h => List.mem_append_left _ (pick_mem lp h))
        (fun h => List.mem_append_right _ (pick_mem lg h))
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨qs, u, eu, hu, kq, lq, su⟩ := sim_gen d s ps gs hp hg lp lg (by omega)
    obtain ⟨rs, v, ev, hv, kr, lr, sv⟩ :=
      sim_prop d u ps (hu.valid hz) (hu.valid ho)
        (fun x => (hu.old _ _ hz).trans (vz x)) (fun x => (hu.old _ _ ho).trans (vo x))
        (hp.keep hu) lp (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨as, bs, t, et, ht, ha, hb, la, lb, st⟩ :=
      ih (2 * d) v rs qs (huv.valid hz) (huv.valid ho)
        (fun x => (huv.old _ _ hz).trans (vz x)) (fun x => (huv.old _ _ ho).trans (vo x))
        kr (kq.keep hv) lr lq (by rw [huv.rand]; omega)
    refine ⟨as, bs, t, ?_, (huv.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega),
      ha, hb, la, lb, fun P U V hP hU hV => ?_⟩
    · rw [ksLoopM]
      exact (bind_run eu).trans ((bind_run ev).trans et)
    obtain ⟨L, W, c₁, hL, hW, m₁⟩ := split_region s u t P hP
    obtain ⟨M, R, c₂, hM, hR, m₂⟩ := split_region u v t W hW
    obtain ⟨A, B, cA, cB, tr⟩ := st R U V hR (by omega) (by omega)
    obtain ⟨C, cC, tm⟩ := sv M A hM (by omega)
    obtain ⟨X, Y, cX, cY, tl⟩ := su L B hL (by omega)
    have tmr := join_pick tm tr m₂ kq lq B Finset.Subset.rfl
    have h := join_pick tl tmr m₁ hp lp C (by rw [Finset.union_comm])
    refine ⟨X ∪ C, Y, (Finset.card_union_le _ _).trans (by omega), by omega,
      (h.mono ?_ Finset.Subset.rfl).cast (by rw [Nat.succ_mul m]; omega)⟩
    rw [pick_union, Finset.union_right_comm]

private theorem finish (m : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 ≤ N) :
    ∃ as bs l ds u cs v zs t, ksLoopM base z o m 1 ps gs s = ((as, bs), l) ∧
      ksGenM base (2 ^ m) as bs l = (ds, u) ∧ shlSharesByM 1 ds u = (cs, v) ∧
      xorSharesM ps cs v = (zs, t) ∧
      Step s t (m * (3 * iswGates n + 3 * n) + (iswGates n + 2 * n) + n + n)
        (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2) (m * (3 * (n * n)) + n * n) ∧
      zs.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2)
            (pick ps (O ∪ X) ∪ pick gs Y) (P ∪ pick zs O) := by
  obtain ⟨as, bs, l, el, hl, ha, hb, la, lb, sl⟩ :=
    ksLoop_transfer m 1 s ps gs hz ho vz vo hp hg lp lg (by omega)
  obtain ⟨ds, u, eu, hu, hd, ld, su⟩ :=
    sim_gen (2 ^ m) l as bs ha hb la lb (by rw [hl.rand]; omega)
  have hlu := hl.trans hu
  obtain ⟨cs, v, ev, hv, hcs, lc, sv⟩ :=
    sim_shlShares u ds hd ld (by rw [hlu.rand]; omega)
  have hlv := hlu.trans hv
  obtain ⟨zs, t, et, ht, _, lz, st⟩ :=
    sim_xorShares v ps cs (hp.keep hlv) hcs lp lc (by rw [hlv.rand]; omega)
  refine ⟨as, bs, l, ds, u, cs, v, zs, t, el, eu, ev, et, hlv.trans ht, lz,
    fun P O hP hc => ?_⟩
  obtain ⟨P₁, Q₁, c₁, h₁, q₁, m₁⟩ := split_region s l t P hP
  obtain ⟨P₂, Q₂, c₂, h₂, q₂, m₂⟩ := split_region l u t Q₁ q₁
  obtain ⟨P₃, P₄, c₃, h₃, h₄, m₃⟩ := split_region u v t Q₂ q₂
  obtain ⟨D, cD, t₄⟩ := st P₄ O h₄
  obtain ⟨E, cE, t₃⟩ := sv P₃ (O ∪ D) h₃
  have := Finset.card_union_le O D
  have := Finset.card_union_le (O ∪ D) E
  obtain ⟨A, B, cA, cB, t₂⟩ := su P₂ (O ∪ D ∪ E) h₂ (by omega)
  obtain ⟨X, Y, cX, cY, t₁⟩ := sl P₁ A B h₁ (by omega) (by omega)
  have t₃₄ := join_pick t₃ t₄ m₃ (hp.keep hlu) lp (O ∪ D) (by rw [Finset.union_comm])
  have t₂₃₄ := join_pick t₂ t₃₄ m₂ (hp.keep hl) lp (O ∪ D) Finset.Subset.rfl
  have h := join_pick t₁ t₂₃₄ m₁ hp lp (O ∪ D) Finset.Subset.rfl
  refine ⟨D ∪ X, Y, (Finset.card_union_le _ _).trans (by omega), by omega,
    (h.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  rw [← Finset.union_assoc O, pick_union ps (O ∪ D)]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

private theorem const_transfer {s u : Word.State k N} {v : BitVec k}
    (hu : Step s u 1 0 0) (vu : ∀ x, valAt u x (N + s.size) = v)
    (hr : base + s.nextRand ≤ N) (Q : Finset WireId) (hq : ∀ j ∈ Q, Region base s u j) :
    Transfer base s u 0 ∅ (Q ∪ ∅) := by
  have he (j) (hj : j ∈ Q) : j = N + s.size := by
    rcases region_cases hu (hq j hj) with h | ⟨i, _⟩
    · rw [hu.size] at h
      exact Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1
    · exact Fin.elim0 i
  rw [Finset.union_empty]
  have hn : Known base s [] := by simp [Known]
  exact Transfer.deterministic hu hr hn (by simp) (fun j hj => (he j hj).symm ▸ hu.last)
    (fun x y _ j hj => by rw [he j hj, vu, vu])

private theorem initial (R : ℕ) (s : Word.State k N) (xs ys : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + ksAddRand n R ≤ N) :
    ∃ zs t, ksAddM base z R xs ys s = (zs, t) ∧
      Step s t (ksAddGates n R) (ksAddRand n R) (ksAddAnds n R) ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t (ksAddRand n R)
            (pick xs (O ∪ X) ∪ pick ys (O ∪ Y)) (P ∪ pick zs O) := by
  unfold ksAddRand at hr
  obtain ⟨u, eu, hu, vu⟩ := run_const s (BitVec.allOnes k)
  obtain ⟨ps, p, ep, hp, kp, lp, sp⟩ :=
    sim_xorShares u xs ys (hx.keep hu) (hy.keep hu) lx ly (by rw [hu.rand]; omega)
  have hup := hu.trans hp
  obtain ⟨gs, g, eg, hg, kg, lg, sg⟩ :=
    sim_isw p xs ys (hx.keep hup) (hy.keep hup) lx ly (by rw [hup.rand]; omega)
  have hpg := hp.trans hg
  have hsg := hu.trans hpg
  obtain ⟨as, bs, l, ds, a, cs, b, zs, t, el, ea, eb, et, ht, lz, st⟩ :=
    finish (R - 1) g ps gs (hsg.valid hz) (hpg.valid hu.last)
      (fun x => (hsg.old _ _ hz).trans (vz x)) (fun x => (hpg.old _ _ hu.last).trans (vu x))
      (kp.keep hg) kg lp lg (by rw [hsg.rand]; omega)
  refine ⟨zs, t, ?_, (hsg.trans ht).cast (by unfold ksAddGates; omega)
    (by unfold ksAddRand; omega) (by unfold ksAddAnds; omega), lz, fun P O hP hc => ?_⟩
  · unfold ksAddM
    exact (bind_run eu).trans ((bind_run ep).trans ((bind_run eg).trans
      ((bind_run el).trans ((bind_run ea).trans ((bind_run eb).trans et)))))
  obtain ⟨P₀, Q, c₀, h₀, hQ, m₀⟩ := split_region s u t P hP
  obtain ⟨P₁, S, c₁, h₁, hS, m₁⟩ := split_region u p t Q hQ
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region p g t S hS
  obtain ⟨A, B, cA, cB, t₃⟩ := st P₃ O h₃ (by omega)
  obtain ⟨X, Y, cX, cY, t₂⟩ := sg P₂ B h₂ (by omega)
  obtain ⟨L, cL, t₁⟩ := sp P₁ (O ∪ A) h₁
  have t₀ := const_transfer hu vu (by omega) P₀ h₀
  have t₂₃ := join_pick t₂ t₃ m₂ kp lp (O ∪ A) (by rw [Finset.union_comm])
  have keep (U V : Finset (Fin n)) (j) (hj : j ∈ pick xs U ∪ pick ys V) :
      j ∈ xs ++ ys := (Finset.mem_union.mp hj).elim
    (fun e => List.mem_append_left _ (pick_mem lx e))
    (fun e => List.mem_append_right _ (pick_mem ly e))
  have tr := join_keep t₁ t₂₃ m₁ _ ((hx.append hy).keep hu) (keep X Y)
    (by rw [Finset.union_comm])
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₂.card) :
      (A ∪ L ∪ I).card ≤ P.card := by
    have := Finset.card_union_le A L
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨A ∪ L ∪ X, A ∪ L ∪ Y, extra X cX, extra Y cY, ?_⟩
  have h := join_keep t₀ tr m₀ _ (hx.append hy) (keep (O ∪ (A ∪ L ∪ X))
    (O ∪ (A ∪ L ∪ Y))) (by
      simp only [Finset.empty_union, ← Finset.union_assoc]
      rw [pick_union xs _ X, pick_union ys _ Y]
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      tauto)
  rw [Finset.empty_union] at h
  exact h.cast (by unfold ksAddRand; omega)

/-- The adder admits separate sets of extra input indices at every round
parameter. The final generate update runs also when the parameter is zero. -/
theorem ksAdd_separateIndices (n k R : ℕ) :
    SeparateIndices ((ksAdd n k R).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · intro P A hp
    obtain ⟨B, cB, hB⟩ := MixedPINI.isPINI_zero ((ksAdd n k R).toGadget (wordInterp k))
      P A (by omega)
    exact ⟨B, B, cB, cB, by simpa only [ite_self] using hB⟩
  let s := BuildState.empty (wordSignature k) (2 * n + ksAddRand n R)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, et, ht, ld, sim⟩ :=
    initial (base := randId 2 n 0) (n := n) R u _ _ hu.last vu
      (known_shares u 0 (by decide)) (known_shares u 1 (by decide))
      (by simp [shareIds]) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
  have he : (ksAddBody n k R).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  intro P O hP
  obtain ⟨raw, Q, hc, hQ, top⟩ := secure_top (ksAddBody n k R) u t ds he ld hu.size ur vu ht P
  replace hc : raw.card + Q.card ≤ P.card := hc
  obtain ⟨X, Y, cX, cY, h⟩ := sim Q O hQ (by omega)
  have bound (i) (I : Finset (Fin n)) (hi : I.card ≤ Q.card) :
      (CGV.sharesIn n i raw ∪ I).card ≤ P.card :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add (card_sharesIn n i raw) hi).trans hc)
  refine ⟨CGV.sharesIn n 0 raw ∪ X, CGV.sharesIn n 1 raw ∪ Y,
    bound 0 X cX, bound 1 Y cY, fun x y hxy => ?_⟩
  have e : ((Finset.univ : Finset (Fin 1)) ×ˢ O).image Prod.snd = O := by ext; simp
  refine top (Finset.univ ×ˢ O) _ (by rw [e]; exact h) x y (fun i j hj => ?_) (fun j hj => ?_)
  · apply hxy i j
    fin_cases i <;> simp [CGV.sharesIn] at hj ⊢ <;> tauto
  · rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (read_shares u x _ 0 i).trans ((hxy 0 i (by
        simp only [↓reduceIte, Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares u y _ 0 i).symm)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (read_shares u x _ 1 i).trans ((hxy 1 i (by
        simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares u y _ 1 i).symm)

/-- At order `n - 1`, the requested output indices and at most one extra
index per internal probe suffice for each operand. -/
theorem ksSecAdd_separateIndices (n k : ℕ) :
    SeparateIndices ((ksSecAdd n k).toGadget (wordInterp k)) (n - 1) :=
  ksAdd_separateIndices n k (ksRounds k)

end Masking.PINIJoined
