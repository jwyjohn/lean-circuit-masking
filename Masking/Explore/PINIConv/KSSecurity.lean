/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSRound

/-!
# Non-interference of the prefix adder

Parameter `R` gives `max R 1` rounds. For probes `P` in the region and output
requests `O` with `P.card + O.card < n`, the loop and final generate update need
at most `P.card` propagate shares. The final XOR also uses the original propagate
shares. The complete adder needs at most `P.card + O.card` shares of each input.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace KS

variable {k N base n : ℕ} {z o : WireId}

private theorem sim_loop (m d e : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 ≤ N) :
    ∃ as bs l ys t, ksLoopM base z o m d ps gs s = ((as, bs), l) ∧
      ksGenM base e as bs l = (ys, t) ∧
      Step s t (m * (3 * iswGates n + 3 * n) + (iswGates n + 2 * n))
        (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2) (m * (3 * (n * n)) + n * n) ∧
      Known base t ys ∧ ys.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2)
            (pick ps X ∪ pick gs Y) (P ∪ pick ys O) := by
  induction m generalizing d s ps gs with
  | zero =>
    obtain ⟨ys, t, et, ht, hy, ly, st⟩ := sim_gen e s ps gs hp hg lp lg (by omega)
    exact ⟨ps, gs, s, ys, t, rfl, et, by simpa using ht, hy, ly, by simpa using st⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨qs, u, eu, hu, hq, lq, su⟩ := sim_gen d s ps gs hp hg lp lg (by omega)
    obtain ⟨rs, v, ev, hv, hs, ls, sv⟩ :=
      sim_prop d u ps (hu.valid hz) (hu.valid ho)
        (fun x => (hu.old _ _ hz).trans (vz x)) (fun x => (hu.old _ _ ho).trans (vo x))
        (hp.keep hu) lp (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨as, bs, l, ys, t, el, et, ht, hy, ly, st⟩ :=
      ih (2 * d) v rs qs (huv.valid hz) (huv.valid ho)
        (fun x => (huv.old _ _ hz).trans (vz x)) (fun x => (huv.old _ _ ho).trans (vo x))
        hs (hq.keep hv) ls lq (by rw [huv.rand]; omega)
    refine ⟨as, bs, l, ys, t, ?_, et, (huv.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega), hy, ly,
      fun P O hP hc => ?_⟩
    · rw [ksLoopM]
      exact (bind_run eu).trans ((bind_run ev).trans el)
    obtain ⟨P₁, R, c₁, h₁, hR, m₁⟩ := split_region s u t P hP
    obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R hR
    obtain ⟨U, V, cU, cV, t₃⟩ := st P₃ O h₃ (by omega)
    obtain ⟨A, cA, t₂⟩ := sv P₂ U h₂ (by omega)
    obtain ⟨X, Y, cX, cY, t₁⟩ := su P₁ V h₁ (by omega)
    have t₂₃ := join_pick t₂ t₃ m₂ hq lq V Finset.Subset.rfl
    have h := join_pick t₁ t₂₃ m₁ hp lp A (by rw [Finset.union_comm])
    refine ⟨X ∪ A, Y, (Finset.card_union_le _ _).trans (by omega), by omega,
      (h.mono ?_ Finset.Subset.rfl).cast (by rw [Nat.succ_mul m]; omega)⟩
    rw [pick_union, Finset.union_right_comm]

private theorem sim_finish (R : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + (R - 1) * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 ≤ N) :
    ∃ as bs l ds u cs v zs t, ksLoopM base z o (R - 1) 1 ps gs s = ((as, bs), l) ∧
      ksGenM base (2 ^ (R - 1)) as bs l = (ds, u) ∧ shlSharesByM 1 ds u = (cs, v) ∧
      xorSharesM ps cs v = (zs, t) ∧
      Step s t ((R - 1) * (3 * iswGates n + 3 * n) + (iswGates n + 2 * n) + n + n)
        ((R - 1) * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2)
        ((R - 1) * (3 * (n * n)) + n * n) ∧
      Known base t zs ∧ zs.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t ((R - 1) * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2)
            (pick ps X ∪ pick gs Y) (P ∪ pick zs O) := by
  obtain ⟨as, bs, l, ds, u, el, eu, hu, hd, ld, su⟩ :=
    sim_loop (R - 1) 1 (2 ^ (R - 1)) s ps gs hz ho vz vo hp hg lp lg hr
  obtain ⟨cs, v, ev, hv, hcs, lc, sv⟩ := sim_shlShares u ds hd ld (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨zs, t, et, ht, hzs, lz, st⟩ :=
    sim_xorShares v ps cs (hp.keep huv) hcs lp lc (by rw [huv.rand]; omega)
  refine ⟨as, bs, l, ds, u, cs, v, zs, t, el, eu, ev, et, huv.trans ht, hzs, lz,
    fun P O hP hc => ?_⟩
  obtain ⟨P₁, Q, c₁, h₁, hQ, m₁⟩ := split_region s u t P hP
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t Q hQ
  obtain ⟨L, cL, t₃⟩ := st P₃ O h₃
  obtain ⟨H, cH, t₂⟩ := sv P₂ (O ∪ L) h₂
  have cOL := Finset.card_union_le O L
  have cOLH := Finset.card_union_le (O ∪ L) H
  obtain ⟨X, Y, cX, cY, t₁⟩ := su P₁ (O ∪ L ∪ H) h₁ (by omega)
  have t₂₃ := join_pick t₂ t₃ m₂ (hp.keep hu) lp (O ∪ L) (by rw [Finset.union_comm])
  have h := join_pick t₁ t₂₃ m₁ hp lp (O ∪ L) Finset.Subset.rfl
  refine ⟨X ∪ (O ∪ L), Y, (Finset.card_union_le _ _).trans (by omega), by omega,
    h.mono ?_ Finset.Subset.rfl⟩
  rw [pick_union ps X, Finset.union_right_comm]

private theorem prepend_constant {s u t : Word.State k N} {r : ℕ} {P Q R A B : Finset WireId}
    {v : BitVec k} {xs : List WireId} (hu : Step s u 1 0 0)
    (vu : ∀ x, valAt u x (N + s.size) = v) (hx : Known base s xs)
    (hA : ∀ j ∈ A, j ∈ xs) (hQ : ∀ j ∈ Q, Region base s u j)
    (cover : ∀ j ∈ P, j ∈ Q ∨ j ∈ R) (ht : Transfer base u t r A (R ∪ B)) :
    Transfer base s t r A (P ∪ B) := by
  obtain ⟨_, _, h⟩ := ht.step
  have room := ht.room
  rw [h.rand, hu.rand] at room
  have eq (j) (hj : j ∈ Q) : j = N + s.size := by
    rcases hQ j hj with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · rw [hu.size] at hi
      exact Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    · rw [hu.rand] at hi
      exact (Nat.not_lt_of_ge lo hi).elim
  have tr : Transfer base s u 0 A (Q ∪ A) := by
    refine Transfer.deterministic hu (by omega) hx hA (fun j hj => ?_) (fun x y hxy j hj => ?_)
    · rcases Finset.mem_union.mp hj with e | e
      · rw [eq j e]
        exact hu.last
      · exact hu.valid (hx.valid _ (hA j e))
    · rcases Finset.mem_union.mp hj with e | e
      · rw [eq j e, vu, vu]
      · have hj' := hx.valid _ (hA j e)
        rw [hu.old _ _ hj', hu.old _ _ hj', hxy j e]
  exact (join tr ht cover Finset.Subset.rfl).cast (Nat.zero_add _)

/-- For probes in the adder region with `P.card + O.card < n`, the simulator
requests at most `P.card + O.card` shares of each operand. -/
theorem sim_add (R : ℕ) (s : Word.State k N) (xs ys : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + ksAddRand n R ≤ N) :
    ∃ zs t, ksAddM base z R xs ys s = (zs, t) ∧
      Step s t (ksAddGates n R) (ksAddRand n R) (ksAddAnds n R) ∧
      Known base t zs ∧ zs.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (ksAddRand n R) (pick xs X ∪ pick ys Y) (P ∪ pick zs O) := by
  unfold ksAddRand at hr
  obtain ⟨u, eu, hu, vu⟩ := run_const s (BitVec.allOnes k)
  obtain ⟨ps, p, ep, hp, kp, lp, sp⟩ :=
    sim_xorShares u xs ys (hx.keep hu) (hy.keep hu) lx ly (by rw [hu.rand]; omega)
  have hup := hu.trans hp
  obtain ⟨gs, g, eg, hg, kg, lg, sg⟩ :=
    sim_isw p xs ys (hx.keep hup) (hy.keep hup) lx ly (by rw [hup.rand]; omega)
  have hpg := hp.trans hg
  have hsg := hu.trans hpg
  obtain ⟨as, bs, l, ds, a, cs, b, zs, t, el, ea, eb, et, ht, kz, lz, st⟩ :=
    sim_finish R g ps gs (hsg.valid hz) (hpg.valid hu.last)
      (fun x => (hsg.old _ _ hz).trans (vz x)) (fun x => (hpg.old _ _ hu.last).trans (vu x))
      (kp.keep hg) kg lp lg (by rw [hsg.rand]; omega)
  refine ⟨zs, t, ?_, (hsg.trans ht).cast ?_ ?_ ?_, kz, lz, fun P O hP hc => ?_⟩
  · unfold ksAddM
    exact (bind_run eu).trans ((bind_run ep).trans ((bind_run eg).trans
      ((bind_run el).trans ((bind_run ea).trans ((bind_run eb).trans et)))))
  · unfold ksAddGates
    omega
  · unfold ksAddRand
    omega
  · unfold ksAddAnds
    omega
  obtain ⟨P₀, Q, c₀, h₀, hQ, m₀⟩ := split_region s u t P hP
  obtain ⟨P₁, S, c₁, h₁, hS, m₁⟩ := split_region u p t Q hQ
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region p g t S hS
  obtain ⟨A, B, cA, cB, t₃⟩ := st P₃ O h₃ (by omega)
  obtain ⟨X, Y, cX, cY, t₂⟩ := sg P₂ B h₂ (by omega)
  obtain ⟨L, cL, t₁⟩ := sp P₁ A h₁
  have t₂₃ := join_pick t₂ t₃ m₂ kp lp A (by rw [Finset.union_comm])
  have keep (U V : Finset (Fin n)) (j) (hj : j ∈ pick xs U ∪ pick ys V) :
      j ∈ xs ++ ys := (Finset.mem_union.mp hj).elim
    (fun e => List.mem_append_left _ (pick_mem lx e))
    (fun e => List.mem_append_right _ (pick_mem ly e))
  have h := join_keep t₁ t₂₃ m₁ _ ((hx.append hy).keep hu) (keep X Y) (by rw [Finset.union_comm])
  have cAL := Finset.card_union_le A L
  refine ⟨A ∪ L ∪ X, A ∪ L ∪ Y, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), ?_⟩
  refine prepend_constant hu vu (hx.append hy) (keep _ _) h₀ m₀
    ((h.mono ?_ Finset.Subset.rfl).cast (by unfold ksAddRand; omega))
  rw [pick_union xs (A ∪ L), pick_union ys (A ∪ L)]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  grind

end KS

/-- The adder satisfies NI at order `n - 1` for every parameter `R`,
including zero, which runs one round. -/
theorem ksAdd_isNI (n k R : ℕ) :
    IsNI ((ksAdd n k R).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · rw [show n - 1 = 0 by omega]
    exact isNI_zero _
  let s := BuildState.empty (wordSignature k) (2 * n + ksAddRand n R)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, et, ht, _, ld, sim⟩ :=
    KS.sim_add (base := randId 2 n 0) (n := n) R u _ _ hu.last vu
      (known_shares u 0 (by decide)) (known_shares u 1 (by decide))
      (by simp [shareIds]) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
  refine isNI_of_transfer (Nat.pos_of_ne_zero hn) (ksAddBody n k R) u t ds
    ((bind_run eu).trans (bind_run et)) ld hu.size ur vu ht fun P hP hc => ?_
  obtain ⟨X, Y, cX, cY, h⟩ := sim P ∅ hP (by rw [Finset.card_empty]; omega)
  exact ⟨X, Y, cX, cY, h.mono Finset.Subset.rfl Finset.subset_union_left⟩

/-- The prefix adder satisfies non-interference at order `n - 1`. -/
theorem ksSecAdd_isNI (n k : ℕ) :
    IsNI ((ksSecAdd n k).toGadget (wordInterp k)) (n - 1) :=
  ksAdd_isNI n k (ksRounds k)

/-- With `n + 1` shares the prefix adder protects against `n` probes. -/
theorem ksSecAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((ksSecAdd (n + 1) k).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (ksSecAdd_isNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

end Masking.PINIConv
