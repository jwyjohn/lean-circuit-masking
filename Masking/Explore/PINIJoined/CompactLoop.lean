/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.RowRefresh

/-!
# Value and simulation invariants of the compact prefix loop

The generate updates retain the original prefix rule. Each propagate
update uses a linear pair refresh and one multiplication. The simulation
accounts for the fresh random ports as well as the intermediate gates.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS

variable {n k N base : ℕ}

private theorem gen_value (d : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N)
    {ys : List WireId} {t : Word.State k N} (et : ksGenM base d ps gs s = (ys, t)) :
    ∀ x, total t ys x = total s gs x ^^^ (total s ps x &&& (total s gs x <<< d)) := by
  obtain ⟨qs, u, eu, hu, hq, lq, vu, _⟩ :=
    part_unary (unary_shl d) (isXorLinear_shiftLeft _) s gs hg lg (by omega)
  obtain ⟨rs, v, ev, hv, hs, ls, vv, _⟩ :=
    part_isw u ps qs (hp.keep hu) hq lp lq (by rw [hu.rand]; exact hr)
  have huv := hu.trans hv
  obtain ⟨zs, w, ew, _, _, _, vw, _⟩ :=
    part_xor v gs rs (hg.keep huv) hs lg ls (by rw [huv.rand]; omega)
  have e : ksGenM base d ps gs s = (zs, w) :=
    (bind_run eu).trans ((bind_run ev).trans ew)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans e)
  intro x
  rw [vw, total_keep huv hg.valid, vv, total_keep hu hp.valid, vu]

private theorem propagate (d : ℕ) (s : Word.State k N) (ps : List WireId)
    (hp : Known base s ps) (lp : ps.length = n)
    (hr : base + s.nextRand + 2 * (n * (n - 1) / 2) ≤ N) :
    ∃ ys t, compactPropM base d ps s = (ys, t) ∧
      Step s t (n + n * (n - 1) + iswGates n) (2 * (n * (n - 1) / 2)) (n * n) ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x, total t ys x = total s ps x &&& (total s ps x <<< d)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X : Finset (Fin n), X.card ≤ P.card ∧
          Transfer base s t (2 * (n * (n - 1) / 2)) (pick ps X) (P ∪ pick ys O) := by
  obtain ⟨qs, u, eu, hu, hq, lq, vu, su⟩ :=
    part_unary (unary_shl d) (isXorLinear_shiftLeft _) s ps hp lp (by omega)
  obtain ⟨rs, v, ev, hv, hs, ls, vv, sv⟩ :=
    rowRefresh_transfer u qs hq lq (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨ys, t, et, ht, hy, ly, vt, st⟩ :=
    part_isw v ps rs (hp.keep huv) hs lp ls (by rw [huv.rand]; omega)
  refine ⟨ys, t, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast rfl (by omega) (by omega), hy, ly, fun x => ?_, fun P O hP hc => ?_⟩
  · rw [vt, total_keep huv hp.valid, vv, vu]
  obtain ⟨L, Q, c₁, hl, hq', m₁⟩ := split_region s u t P hP
  obtain ⟨M, R, c₂, hm, hr', m₂⟩ := split_region u v t Q hq'
  obtain ⟨X, Y, cX, cY, tr⟩ := st R O hr' (by omega)
  obtain ⟨A, cA, tm⟩ := sv M Y hm (by omega)
  obtain ⟨B, cB, tl⟩ := su L A hl
  have tmr := join_pick tm tr m₂ (hp.keep hu) lp X (by rw [Finset.union_comm])
  have h := join_pick tl tmr m₁ hp lp X Finset.Subset.rfl
  have := Finset.card_union_le A B
  refine ⟨A ∪ B ∪ X, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [pick_union ps (A ∪ B)]
  exact h.cast (by omega)

/-- For input totals `ksP a b i` and `ksG a b i`, the result is `ksG a b (i + m + 1)`.
For regional probes with `P.card + O.card < n`, at most `P.card` propagate
shares and `P.card + O.card` generate shares suffice. -/
theorem compactLoop_transfer (m i : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, compactLoopM base m (2 ^ i) ps gs s = (ys, t) ∧
      Step s t (m * (7 * n ^ 2 - 2 * n) + (iswGates n + 2 * n))
        (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2) (m * (2 * (n * n)) + n * n) ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x a b, total s ps x = ksP a b i → total s gs x = ksG a b i →
        total t ys x = ksG a b (i + m + 1)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2)
            (pick ps X ∪ pick gs Y) (P ∪ pick ys O) := by
  induction m generalizing i s ps gs with
  | zero =>
    obtain ⟨ys, t, et, ht, hy, ly, st⟩ := sim_gen (2 ^ i) s ps gs hp hg lp lg (by omega)
    refine ⟨ys, t, et, by simpa using ht, hy, ly, fun x a b ha hb => ?_, by simpa using st⟩
    rw [gen_value _ s ps gs hp hg lp lg (by omega) et, ha, hb, Nat.add_zero, ksG]
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    have room : base + s.nextRand + n * (n - 1) / 2 ≤ N := by omega
    obtain ⟨qs, u, eu, hu, hq, lq, su⟩ := sim_gen (2 ^ i) s ps gs hp hg lp lg room
    obtain ⟨rs, v, ev, hv, hs, ls, vv, sv⟩ :=
      propagate (2 ^ i) u ps (hp.keep hu) lp (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨ys, t, et, ht, hy, ly, vt, st⟩ :=
      ih (i + 1) v rs qs hs (hq.keep hv) ls lq (by rw [huv.rand]; omega)
    refine ⟨ys, t, ?_, (huv.trans ht).cast ?_ (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega), hy, ly, fun x a b ha hb => ?_, fun P O hP hc => ?_⟩
    · rw [compactLoopM]
      rw [pow_succ'] at et
      exact (bind_run eu).trans ((bind_run ev).trans et)
    · have := iswGates_add n
      have hd : n * (n - 1) + n = n ^ 2 := by
        rw [Nat.mul_sub, Nat.mul_one, ← pow_two]
        exact Nat.sub_add_cancel (Nat.le_self_pow (by decide) _)
      rw [Nat.succ_mul m]
      omega
    · rw [show i + (m + 1) + 1 = i + 1 + m + 1 by omega]
      apply vt x a b
      · rw [vv, total_keep hu hp.valid, ha, ksP]
      · rw [total_keep hv hq.valid, gen_value _ s ps gs hp hg lp lg room eu, ha, hb, ksG]
    obtain ⟨L, Q, c₁, hl, hq', m₁⟩ := split_region s u t P hP
    obtain ⟨M, R, c₂, hm, hr', m₂⟩ := split_region u v t Q hq'
    obtain ⟨A, B, cA, cB, tr⟩ := st R O hr' (by omega)
    obtain ⟨D, cD, tm⟩ := sv M A hm (by omega)
    obtain ⟨X, Y, cX, cY, tl⟩ := su L B hl (by omega)
    have tmr := join_pick tm tr m₂ hq lq B Finset.Subset.rfl
    have h := join_pick tl tmr m₁ hp lp D (by rw [Finset.union_comm])
    refine ⟨X ∪ D, Y, (Finset.card_union_le _ _).trans (by omega), by omega,
      (h.mono ?_ Finset.Subset.rfl).cast (by rw [Nat.succ_mul m]; omega)⟩
    rw [pick_union, Finset.union_right_comm]

end Masking.PINIJoined
