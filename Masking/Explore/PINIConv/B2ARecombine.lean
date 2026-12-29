/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2AExecution

/-!
# Simulation of Boolean recombination given the total

For `d + 1` shares and `d ≥ 3`, use `d` layers and at most `d` local probes.
A probe in a refresh costs at most one share if both executions use the
same masks. In a layer with no probe, a change of masks matches all the
refreshed shares when the two totals agree. This handles the entire suffix,
including the XOR chain. If every layer has a probe, the budget leaves no
probe for that chain. For `d ≤ 2` a direct fold suffices.
-/

@[expose] public section

namespace Masking.PINIConv.B2A

open Cslib.Circuits Word BCZ Coron CGV

variable {k N base n m : ℕ} {s u t : Word.State k N} {xs ys : List WireId}

private def layer (a : Words (n + 1) k) (ρ : Words n k) : Words (n + 1) k :=
  Fin.snoc (α := fun _ => BitVec k) (fun i => a i.castSucc ^^^ ρ i)
    (a (Fin.last n) ^^^ xorSum ρ)

private theorem layer_total (a : Words (n + 1) k) (ρ : Words n k) :
    xorSum (layer a ρ) = xorSum a := by
  rw [xorSum_castSucc, xorSum_castSucc a]
  simp only [layer, Fin.snoc_castSucc, Fin.snoc_last, xorSum_xor]
  rw [BitVec.xor_comm (a (Fin.last n)), ← BitVec.xor_assoc]
  simp [BitVec.xor_assoc]

private theorem layer_match (a b : Words (n + 1) k) (he : xorSum a = xorSum b) :
    ∃ d : Equiv.Perm (Words n k), ∀ ρ, layer a ρ = layer b (d ρ) := by
  refine ⟨Coron.shift (fun i : Fin n => a i.castSucc ^^^ b i.castSucc), fun ρ =>
    xorEncoding_isCancellative (n + 1) k _ _ (Fin.last n) (fun i hi => ?_) ?_⟩
  · cases i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i =>
      simp only [layer, Fin.snoc_castSucc, shift_apply]
      rw [BitVec.xor_comm (a i.castSucc) (b i.castSucc),
        BitVec.xor_comm (ρ i) (b i.castSucc ^^^ a i.castSucc)]
      simp [← BitVec.xor_assoc]
  · exact (layer_total _ _).trans (he.trans (layer_total _ _).symm)

private theorem layer_read (tr : LastTrace s u base n xs ys) (x : Words N k) :
    ports (n + 1) u ys x = layer (ports (n + 1) s xs x) (masks n base s x) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [layer, Fin.snoc_last]
    exact tr.acc x
  | cast i =>
    rw [layer, Fin.snoc_castSucc]
    exact tr.item x i

private theorem layer_local (h : Step s u (2 * n) n 0) (hr : base + s.nextRand + n ≤ N)
    (tr : LastTrace s u base n xs ys) (j : WireId) :
    ∃ i : Fin (n + 1), Region base s u j → ∀ x y,
      ports (n + 1) s xs x i = ports (n + 1) s xs y i →
      masks n base s x = masks n base s y → valAt u x j = valAt u y j := by
  by_cases hj : Region base s u j
  · rcases region_cases h hj with ⟨lo, hi⟩ | ⟨i, rfl⟩
    · rcases tr.gate j lo hi with ⟨i, e⟩ | e
      · refine ⟨i.castSucc, fun _ x y hx hm => ?_⟩
        rw [e, e, hm]
        exact congrArg (· ^^^ _) hx
      · exact ⟨Fin.last n, fun _ => e⟩
    · have hi : base + s.nextRand + i.val < N + s.size := by omega
      exact ⟨0, fun _ x y _ hm => (h.old _ _ hi).trans
        ((congrFun hm i).trans (h.old _ _ hi).symm)⟩
  · exact ⟨0, fun h => (hj h).elim⟩

private def agree (S : Finset (Fin (n + 1))) (a b : Words (n + 1) k) : Prop :=
  xorSum a = xorSum b ∧ ∀ i ∈ S, a i = b i

private theorem small_gate {a : WireId} (hx : Valid s xs) (lx : xs.length = n + 1)
    (he : recombineM base 0 xs s = (a, t)) (hn : n ≤ 2)
    {j : WireId} (hj : Region base s t j) {x y : Words N k}
    (ht : total s xs x = total s xs y)
    (hl : BCZ.read s xs x n = BCZ.read s xs y n) : valAt t x j = valAt t y j := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil
    (show xs ≠ [] by intro h; simp [h] at lx)
  have lb : bs.length = n := Nat.succ.inj lx
  subst n
  rw [recombineM, BuildM.bind_apply, BuildM.getWire_eq _ _ _ (by simp)] at he
  change bs.foldlM (fun c b => Word.xor c b) b s = (a, t) at he
  cases bs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (b, s) = (a, t) from he)
    rcases hj with h | h <;> exact (Nat.not_lt_of_ge h.1 h.2).elim
  | cons c cs =>
    obtain ⟨v, ev, hv, vv⟩ := run_xor s (hx b (by simp)) (hx c (by simp))
    rw [List.foldlM_cons, BuildM.bind_apply, ev] at he
    cases cs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (N + s.size, v) = (a, t) from he)
      have ej : j = N + s.size := by
        rcases region_cases hv hj with h | ⟨i, _⟩
        · rw [hv.size] at h
          exact Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1
        · exact i.elim0
      rw [ej, vv, vv]
      simpa [total] using ht
    | cons d ds =>
      have hd : ds = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
      subst ds
      obtain ⟨w, ew, hw, vw⟩ := run_xor v hv.last (hv.valid (hx d (by simp)))
      rw [List.foldlM_cons, BuildM.bind_apply, ew] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (N + v.size, w) = (a, t) from he)
      have hj' : j = N + s.size ∨ j = N + v.size := by
        rcases region_cases (hv.trans hw) hj with h | ⟨i, _⟩
        · rw [hw.size, hv.size] at h
          rw [hv.size]
          exact (Nat.eq_or_lt_of_le h.1).elim (fun e => Or.inl e.symm)
            (fun h' => Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h.2) h'))
        · exact i.elim0
      change valAt s x d = valAt s y d at hl
      simp only [total, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        ← BitVec.xor_assoc, hl] at ht
      have eq : valAt v x (N + s.size) = valAt v y (N + s.size) := by
        rw [vv, vv]
        simpa using congrArg (· ^^^ valAt s y d) ht
      rcases hj' with rfl | rfl
      · rw [hw.old _ _ hv.last, hw.old _ _ hv.last, eq]
      · rw [vw, vw, eq, hv.old _ _ (hx d (by simp)), hv.old _ _ (hx d (by simp)), hl]

private theorem bare_sim {a : WireId} (hx : Valid s xs) (lx : xs.length = n + 1)
    (he : recombineM base 0 xs s = (a, t)) (P : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) :
    ∃ S : Finset (Fin (n + 1)), (P.card ≤ 0 ∨ n ≤ 2 → S.card ≤ P.card) ∧
      Sim (n + 1) 0 base (agree S) s t xs P := by
  rcases Finset.eq_empty_or_nonempty P with rfl | hP
  · exact ⟨∅, by simp, fun _ _ _ => ⟨Equiv.refl _, by simp⟩⟩
  have pos := Finset.card_pos.mpr hP
  by_cases hn : n ≤ 2
  · refine ⟨{Fin.last n}, fun _ => by rw [Finset.card_singleton]; exact pos, fun b c hbc =>
      ⟨Equiv.refl _, fun x y hxb hyc _ j hj => small_gate hx lx he hn (hp j hj) ?_ ?_⟩⟩
    · rw [total_eq _ _ lx, total_eq _ _ lx, hxb, hyc]
      exact hbc.1
    · exact (congrFun hxb (Fin.last n)).trans
        ((hbc.2 _ (by simp)).trans (congrFun hyc _).symm)
  refine ⟨Finset.univ, fun h => by omega, fun b c hbc =>
    ⟨Equiv.refl _, fun x y hxb hyc _ j hj => ?_⟩⟩
  have e : ports (n + 1) s xs x = ports (n + 1) s xs y :=
    hxb.trans ((funext fun i => hbc.2 i (Finset.mem_univ _)).trans hyc.symm)
  have hv (l) (hl : l ∈ xs) : valAt s x l = valAt s y l := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact (read_get s xs x i hi).symm.trans
      ((congrFun e ⟨i, hi.trans_eq lx⟩).trans (read_get s xs y i hi))
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil
    (show xs ≠ [] by intro h; simp [h] at lx)
  obtain ⟨z, v, ev, hv', _, _, gates⟩ := run_foldGates s d ds (hx d (by simp))
    (fun j hj => hx j (List.mem_cons_of_mem _ hj))
  rw [recombineM, BuildM.bind_apply, BuildM.getWire_eq _ _ _ (by simp)] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ev.symm.trans he)
  rcases region_cases hv' (hp j hj) with ⟨lo, hi⟩ | ⟨i, _⟩
  · exact gates j lo hi x y (hv _ (by simp)) (fun l hl => hv l (List.mem_cons_of_mem _ hl))
  · exact i.elim0

private theorem layers_sim {a : WireId} (hx : Valid s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + m * n ≤ N) (he : recombineM base m xs s = (a, t))
    (P : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) :
    ∃ S : Finset (Fin (n + 1)), (P.card ≤ m ∨ n ≤ 2 → S.card ≤ P.card) ∧
      Sim (n + 1) (m * n) base (agree S) s t xs P := by
  induction m generalizing s xs P with
  | zero =>
    rw [Nat.zero_mul]
    exact bare_sim hx lx he P hp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * n)] at hr ⊢
    obtain ⟨ys, u, eu, hu, hy, ly, _, tr⟩ :=
      run_refreshLast (base := base) s xs hx lx (by omega)
    have room : base + u.nextRand + m * n ≤ N := by rw [hu.rand]; omega
    rw [recombineM, BuildM.bind_apply, eu] at he
    have et : recombineM base m ys u = (a, t) := he
    obtain ⟨a', t', et', ht, _⟩ := run_recombine m u ys hy ly room
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et'.symm.trans et)
    obtain ⟨Q, R, cr, hQ, hR, cover⟩ := split_region s u _ P hp
    obtain ⟨S, cS, sim⟩ := ih hy ly room et R hR
    choose f hf using layer_local hu (by omega) tr
    let K (b c : Words (n + 1) k) (ρ σ : Words n k) :=
      Q.Nonempty → ρ = σ ∧ ∀ j ∈ Q, b (f j) = c (f j)
    have localEq (x y) (h : K (ports _ s xs x) (ports _ s xs y)
        (masks n base s x) (masks n base s y)) (j) (hj : j ∈ Q) :
        valAt u x j = valAt u y j :=
      hf j (hQ j hj) x y ((h ⟨j, hj⟩).2 j hj) (h ⟨j, hj⟩).1
    have solve : ∃ T : Finset (Fin (n + 1)), (P.card ≤ m + 1 ∨ n ≤ 2 → T.card ≤ P.card) ∧
        ∀ b c : Words (n + 1) k, agree T b c → ∃ d : Equiv.Perm (Words n k), ∀ ρ,
          K b c ρ (d ρ) ∧ agree S (layer b ρ) (layer c (d ρ)) := by
      rcases Finset.eq_empty_or_nonempty Q with h | h
      · refine ⟨∅, by simp, fun b c bc => ?_⟩
        obtain ⟨d, hd⟩ := layer_match b c bc.1
        exact ⟨d, fun ρ => ⟨fun hq => (hq.ne_empty h).elim, by rw [hd]; exact ⟨rfl, by simp⟩⟩⟩
      · refine ⟨Q.image f ∪ S, fun hc => ?_, fun b c bc =>
          ⟨Equiv.refl _, fun ρ => ⟨fun _ => ⟨rfl, fun j hj => bc.2 _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem f hj))⟩, ?_, fun i hi => ?_⟩⟩⟩
        · have := Finset.card_pos.mpr h
          exact (Finset.card_union_le _ _).trans
            ((Nat.add_le_add Finset.card_image_le (cS (by omega))).trans_eq cr)
        · rw [layer_total, layer_total, bc.1]
        · have e := bc.2 _ (Finset.mem_union_right _ hi)
          change layer b ρ i = layer c ρ i
          cases i using Fin.lastCases <;> simp [layer, e]
    obtain ⟨T, cT, sol⟩ := solve
    refine ⟨T, cT, Sim.seq_one (v := u) (ys := ys) layer K hr hu.rand ht.rand
      (layer_read tr) sol sim fun x y hxy h j hj => ?_⟩
    rcases cover j hj with hq | hq
    · have hv := region_bound (hQ j hq) (by omega)
      rw [ht.old _ _ hv, ht.old _ _ hv]
      exact localEq x y hxy j hq
    · exact h j hq

/-- For at most `n` regional probes on `n + 1` shares, the total and at
most one input share per probe suffice, including for the partial XORs. -/
theorem sim_recombine {a : WireId} (hx : Valid s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + ksB2ALayers (n + 1) * n ≤ N)
    (he : recombineM base (ksB2ALayers (n + 1)) xs s = (a, t))
    (P : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) (hc : P.card ≤ n) :
    ∃ S : Finset (Fin (n + 1)), S.card ≤ P.card ∧
      Sim (n + 1) (ksB2ALayers (n + 1) * n) base
        (fun b c => (P.Nonempty → xorSum b = xorSum c) ∧ ∀ i ∈ S, b i = c i) s t xs P := by
  rcases Finset.eq_empty_or_nonempty P with rfl | h
  · exact ⟨∅, by simp, fun _ _ _ => ⟨Equiv.refl _, by simp⟩⟩
  obtain ⟨S, cS, sim⟩ := layers_sim hx lx hr he P hp
  refine ⟨S, cS ?_, fun b c e => sim b c ⟨e.1 h, e.2⟩⟩
  unfold ksB2ALayers
  split <;> omega

end Masking.PINIConv.B2A
