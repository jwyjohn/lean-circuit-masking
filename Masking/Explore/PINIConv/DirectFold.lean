/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FoldCoupling

/-!
# Simulation of the partial pairwise refresh and XOR fold

At each step freeze the last refreshed share and continue on the
remaining prefix. The final gate of that step returns its input total.
The simulation works for any local probe count given this total.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Word BCZ Coron CGV

variable {k N base n g r : ℕ} {s u w t : Word.State k N} {xs ys : List WireId} {a : WireId}

/-- Agreement on the XOR and at most one additional input share per probe suffices. -/
def GivenTotal (base n r : ℕ) (s t : Word.State k N) (xs : List WireId) : Prop :=
  ∀ P : Finset WireId, (∀ j ∈ P, Region base s t j) →
    ∃ S : Finset (Fin n), S.card ≤ P.card ∧ Sim n r base (Agree S) s t xs P

private theorem small (hn : n ≤ 2) (hx : Valid s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand ≤ N) (he : recombineM base 0 xs s = (a, t)) (ht : Step s t n 0 0) :
    GivenTotal base (n + 1) 0 s t xs := by
  intro P hp
  have sub : P ⊆ Finset.Ico (N + s.size) (N + t.size) := by
    intro j hj
    rcases region_cases ht (hp j hj) with h | ⟨i, _⟩
    · exact Finset.mem_Ico.mpr h
    exact i.elim0
  have hc : P.card ≤ n := by
    have := Finset.card_le_card sub
    rw [Nat.card_Ico, ht.size] at this
    omega
  have e : ksB2ALayers (n + 1) = 0 := by rw [ksB2ALayers, ite_eq_left (by omega)]
  obtain ⟨S, cs, sim⟩ := B2A.sim_recombine (base := base) hx lx
    (by simpa [e] using hr) (by rw [e]; exact he) P hp hc
  rw [e, zero_mul] at sim
  exact ⟨S, cs, fun x y h => sim x y ⟨fun _ => h.1, h.2⟩⟩

private theorem step (lx : xs.length = n + 1) (ly : ys.length = n + 1)
    (hr : base + s.nextRand + (n + r) ≤ N)
    (hu : Step s u (2 * n) n 0) (tr : LastTrace s u base n xs ys)
    (hw : Step u w g r 0) (sim : GivenTotal base n r u w (ys.take n))
    (ht : Step w t 1 0 0) (vt : ∀ x, valAt t x (N + w.size) = total s xs x) :
    GivenTotal base (n + 1) (n + r) s t xs := by
  intro P hp
  obtain ⟨Q, U, cu, hq, hU, cover⟩ := split_region s u t P hp
  obtain ⟨R, V, cv, hR, hV, rest⟩ := split_region u w t U hU
  obtain ⟨S, cs, hs⟩ := sim R hR
  choose f hf using label hu (by omega) tr
  obtain ⟨T, ct, sol⟩ := match_front (Q.image f) S k
  have cf : (Q.image f).card ≤ Q.card := Finset.card_image_le
  let K (x y : Words (n + 1) k) (ρ σ : Words n k) :=
    xorSum x = xorSum y ∧ ∀ i ∈ Q.image f, Match i x y ρ σ
  refine ⟨T, by omega, Sim.seq_one (v := u) (ys := ys.take n) front K hr hu.rand hw.rand
    (read_front tr ly) ?_ hs ?_⟩
  · intro x y e
    obtain ⟨d, hd⟩ := sol x y e
    exact ⟨d, fun ρ => ⟨⟨e.1, (hd ρ).1⟩, (hd ρ).2⟩⟩
  intro x y e eq j hj
  rcases cover j hj with h | h
  · have v := region_bound (hq j h) (by rw [hu.rand]; omega)
    rw [(hw.trans ht).old _ _ v, (hw.trans ht).old _ _ v]
    exact hf j (hq j h) x y (e.2 _ (Finset.mem_image_of_mem f h))
  rcases rest j h with h | h
  · have v := region_bound (hR j h) (by rw [hw.rand, hu.rand]; omega)
    rw [ht.old _ _ v, ht.old _ _ v]
    exact eq j h
  rcases region_cases ht (hV j h) with ⟨lo, hi⟩ | ⟨i, _⟩
  · rw [ht.size] at hi
    have ej : j = N + w.size := Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    rw [ej, vt, vt, total_eq _ _ lx, total_eq _ _ lx]
    exact e.1
  exact i.elim0

/-- Each new last share adds one mask per earlier share. -/
theorem foldWords_step (d : ℕ) (hd : 2 ≤ d) : foldWords (d + 1) = d + 1 + foldWords d := by
  have h : 6 ≤ (d + 1) * d := Nat.mul_le_mul (by omega : 3 ≤ d + 1) hd
  have e : (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * (d + 1) := by ring
  unfold foldWords
  omega

private theorem leaf (hn : n ≤ 2) (hx : Valid s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand ≤ N) :
    ∃ a t, recombineM base 0 xs s = (a, t) ∧
      Step s t (2 * foldWords n + n) (foldWords n) 0 ∧ a < N + t.size ∧
      (∀ x, valAt t x a = total s xs x) ∧ GivenTotal base (n + 1) (foldWords n) s t xs := by
  obtain ⟨a, t, et, ht, ha, va⟩ :=
    B2A.run_recombine (base := base) 0 s xs hx lx (by simpa using hr)
  have he : foldWords n = 0 := by
    have := Nat.mul_le_mul (by omega : n + 1 ≤ 3) hn
    unfold foldWords
    omega
  simp only [zero_mul, zero_add] at ht
  rw [he, Nat.mul_zero, Nat.zero_add]
  exact ⟨a, t, et, ht, ha, va, small hn hx lx hr et ht⟩

/-- A fold on n + 1 shares uses the pairs whose larger index is at least three.
The total and at most one share per probe suffice at every probe count. -/
theorem run_fold (s : Word.State k N) (xs : List WireId)
    (hx : Valid s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + foldWords n ≤ N) :
    ∃ a t, fold base n xs s = (a, t) ∧ Step s t (2 * foldWords n + n) (foldWords n) 0 ∧
      a < N + t.size ∧ (∀ x, valAt t x a = total s xs x) ∧
      GivenTotal base (n + 1) (foldWords n) s t xs := by
  induction n generalizing s xs with
  | zero => exact leaf (by decide) hx lx (by omega)
  | succ n ih =>
    rw [fold]
    split
    · exact leaf (by omega) hx lx (by omega)
    next hn =>
      rw [foldWords_step n (by omega)] at hr ⊢
      obtain ⟨ys, u, eu, hu, hy, ly, vu, tr⟩ :=
        run_refreshLast (base := base) s xs hx lx (by omega)
      have frontLen : (ys.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
      have frontValid : Valid u (ys.take (n + 1)) := fun i hi => hy i (List.mem_of_mem_take hi)
      have hb : n + 1 < ys.length := by omega
      have vb := hy _ (List.getElem_mem hb)
      obtain ⟨b, w, ew, hw, bw, vw, sw⟩ := ih u _ frontValid frontLen (by rw [hu.rand]; omega)
      obtain ⟨t, et, ht, vt⟩ := run_xor w bw (hw.valid vb)
      have val (x) : valAt t x (N + w.size) = total s xs x := by
        rw [vt, vw, hw.old _ _ vb, ← vu, total_eq _ _ ly, xorSum_castSucc,
          total_eq _ _ frontLen, read_front tr ly]
        have h : front (ports (n + 1 + 1) s xs x) (masks (n + 1) base s x) =
            fun i : Fin (n + 1) => ports (n + 1 + 1) u ys x i.castSucc :=
          funext fun i => (tr.item x i).symm
        rw [h]
        exact congrArg (_ ^^^ ·) (congrArg (valAt u x) (List.getElem_eq_getD (h := hb) 0))
      refine ⟨_, t, (bind_run eu).trans ((bind_run (BuildM.getWire_eq u ys _ hb)).trans
        ((bind_run ew).trans et)), ((hu.trans hw).trans ht).cast (by omega) rfl rfl,
        ht.last, val, step lx ly hr hu tr hw sw ht val⟩

end Masking.PINIConv.Direct
