/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RefreshProgram
public import Masking.Explore.PINIConv.RecExpand
public import Masking.Gadgets.CGV14.Ripple

/-!
# Simulation through an arbitrary propagate refresh

Assume fewer than `n` regional probes and output requests combined.
The inlined refresh separates the original propagate shares from the
shifted shares. Only probes of the refresh can request shifted shares.
-/

@[expose] public section

namespace Masking.PINIConv.RefreshKS

open Cslib.Circuits Word BCZ Coron CGV

variable {n k N base : ℕ} {c : Rec.Circuit n k}
  {s t : Word.State k N} {xs ys zs : List WireId}

/-- Conditions on the circuit inserted in each nonfinal prefix round. -/
structure Refresh (c : Rec.Circuit n k) : Prop where
  /-- All outputs resolve. -/
  wf : c.WellFormed
  /-- Every random coordinate has an input port. -/
  reads : ReadsRands c
  /-- The refresh preserves the XOR sum for every tape. -/
  value : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun x => x)
  /-- Output requests are free up to the full order. -/
  sni : IsSNI (c.toGadget (wordInterp k)) (n - 1)

/-- The pairwise XOR refresh has all four properties. -/
theorem full (n k : ℕ) : Refresh (fullRefresh n k) :=
  ⟨fullRefresh_wellFormed n k, fullRefresh_readsRands n k,
    fullRefresh_implements n k, fullRefresh_isSNI n k⟩

/-- Decode a shift whose execution is given. -/
theorem shift_value (d : ℕ) (hx : Valid s xs) (lx : xs.length = n)
    (e : shlSharesByM d xs s = (ys, t)) (x : Words N k) :
    total t ys x = total s xs x <<< d := by
  obtain ⟨us, u, eu, _, _, lu, vu, _⟩ := run_unary (unary_shl d) s xs hx lx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.symm.trans eu)
  rw [total_read _ _ lu, funext (vu x), total_read _ _ lx]
  exact xorSum_linear (isXorLinear_shiftLeft d) _

/-- Decode a sharewise XOR whose execution is given. -/
theorem xor_value (hx : Valid s xs) (hy : Valid s ys) (lx : xs.length = n) (ly : ys.length = n)
    (e : xorSharesM xs ys s = (zs, t)) (x : Words N k) :
    total t zs x = total s xs x ^^^ total s ys x := by
  obtain ⟨us, u, eu, _, _, lu, vu, _⟩ := run_xorShares s xs ys hx hy lx ly
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.symm.trans eu)
  rw [total_read _ _ lu, funext (vu x), total_read _ _ lx, total_read _ _ ly]
  exact xorSum_xor _ _

/-- Decode an ISW product whose execution is given. -/
theorem mul_value (hx : Valid s xs) (hy : Valid s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N)
    (e : iswMulM base xs ys s = (zs, t)) (x : Words N k) :
    total t zs x = total s xs x &&& total s ys x := by
  obtain ⟨us, u, eu, _, _, lu, vu, _⟩ := run_isw s hx hy lx ly hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.symm.trans eu)
  exact total_isw lx ly lu (vu x)

private theorem gen_value (d : ℕ) (hx : Valid s xs) (hy : Valid s ys)
    (lx : xs.length = n) (ly : ys.length = n) (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N)
    (e : ksGenM base d xs ys s = (zs, t)) (x : Words N k) :
    total t zs x = total s ys x ^^^ (total s xs x &&& (total s ys x <<< d)) := by
  obtain ⟨us, u, eu, hu, ku, lu, _, _⟩ := run_unary (unary_shl d) s ys hy ly
  obtain ⟨vs, v, ev, hv, kv, lv, vv, _⟩ :=
    run_isw (base := base) u (hu.keep hx) ku lx lu (by rw [hu.rand]; exact hr)
  have h := hu.trans hv
  have et : xorSharesM ys vs v = (zs, t) :=
    ((bind_run eu).trans (bind_run ev)).symm.trans e
  rw [xor_value (h.keep hy) kv ly lv et, total_keep h hy, total_isw lx lu lv (vv x),
    total_keep hu hx, shift_value d hy ly eu]

/-- For regional probes `P` and output requests `O` with `P.card + O.card < n`,
the propagate update needs at most `P.card` inputs. Both costs include the refresh. -/
theorem run_prop (hc : Refresh c) (d : ℕ) (hp : Known base s xs) (lp : xs.length = n)
    (hr : base + s.nextRand + (c.randCount + n * (n - 1) / 2) ≤ N) :
    ∃ ys t, prop c base d xs s = (ys, t) ∧
      Step s t (n + c.size + iswGates n) (c.randCount + n * (n - 1) / 2)
        (c.xorNonlinearCount + n * n) ∧ Known base t ys ∧ ys.length = n ∧
      (∀ x, total t ys x = total s xs x &&& (total s xs x <<< d)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X : Finset (Fin n), X.card ≤ P.card ∧
          Transfer base s t (c.randCount + n * (n - 1) / 2) (pick xs X) (P ∪ pick ys O) := by
  obtain ⟨qs, u, eu, hu, ku, lu, su⟩ := sim_unary (unary_shl d) s xs hp lp (by omega)
  have room : base + u.nextRand + c.randCount ≤ N := by rw [hu.rand]; omega
  obtain ⟨rs, v, ev, hv⟩ := Rec.run_call c hc.wf hc.reads ku lu room
  have huv := hu.trans hv.step
  have room' : base + v.nextRand + n * (n - 1) / 2 ≤ N := by rw [huv.rand]; omega
  obtain ⟨ys, t, et, ht, kt, lt, st⟩ := sim_isw v xs rs (hp.keep huv) (hv.known ku lu room)
    lp hv.len room'
  refine ⟨ys, t, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast rfl (by omega) (by omega), kt, lt, fun x => ?_, fun P O hP h => ?_⟩
  · have eq : xorSum (ports n v rs x) = xorSum (ports n u qs x) := hv.decode hc.value x
    rw [mul_value (huv.keep hp.valid) hv.valid lp hv.len room' et, total_keep huv hp.valid,
      total_eq _ _ hv.len, eq, ← total_eq _ _ lu, shift_value d hp.valid lp eu]
  obtain ⟨Q, R, cq, hq, hr', mq⟩ := split_region s u t P hP
  obtain ⟨A, B, ca, ha, hb, ma⟩ := split_region u v t R hr'
  obtain ⟨X, Y, cx, cy, tt⟩ := st B O hb (by omega)
  obtain ⟨U, _, cU, tv⟩ := hv.sim hc.sni ku lu room A Y ha
  obtain ⟨L, cl, tu⟩ := su Q U hq
  have t₂ := KS.join_pick tv tt ma (hp.keep hu) lp X (by rw [Finset.union_comm])
  have t₁ := KS.join_pick tu t₂ mq hp lp X Finset.Subset.rfl
  have := cU (by omega)
  have := Finset.card_union_le U L
  refine ⟨U ∪ L ∪ X, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [pick_union xs (U ∪ L)]
  exact t₁.cast (Nat.zero_add _)

/-- Simulate the remaining rounds through the final generate update.
When `P.card + O.card < n`, at most `P.card` propagate shares and
`P.card + O.card` generate shares suffice. -/
theorem run_loop (hc : Refresh c) (m i : ℕ) (hp : Known base s xs) (hg : Known base s ys)
    (lp : xs.length = n) (lg : ys.length = n)
    (hr : base + s.nextRand + (m * roundRand c + n * (n - 1) / 2) ≤ N) :
    ∃ ds t l, loop c base m i xs ys s = (ds, t) ∧
      Step s t (m * roundGates c + (iswGates n + 2 * n))
        (m * roundRand c + n * (n - 1) / 2) l ∧ Known base t ds ∧ ds.length = n ∧
      (∀ x a b, total s xs x = ksP a b i → total s ys x = ksG a b i →
        total t ds x = ksG a b (i + m + 1)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n),
          X.card ≤ P.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (m * roundRand c + n * (n - 1) / 2)
            (pick xs X ∪ pick ys Y) (P ∪ pick ds O) := by
  induction m generalizing i s xs ys with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add] at hr ⊢
    obtain ⟨ds, t, et, ht, kt, lt, st⟩ := KS.sim_gen (2 ^ i) s xs ys hp hg lp lg hr
    refine ⟨ds, t, _, et, ht, kt, lt, fun x a b h₁ h₂ => ?_, st⟩
    rw [gen_value _ hp.valid hg.valid lp lg hr et, h₁, h₂, ksG]
  | succ m ih =>
    have rwds : roundRand c = 2 * (n * (n - 1) / 2) + c.randCount := rfl
    rw [Nat.succ_mul] at hr
    have room : base + s.nextRand + n * (n - 1) / 2 ≤ N := by omega
    obtain ⟨gs, u, eu, hu, ku, lu, su⟩ := KS.sim_gen (2 ^ i) s xs ys hp hg lp lg room
    obtain ⟨ps, v, ev, hv, kv, lv, vv, sv⟩ :=
      run_prop hc (2 ^ i) (hp.keep hu) lp (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨ds, t, l, et, ht, kt, lt, vt, st⟩ :=
      ih (i + 1) kv (ku.keep hv) lv lu (by rw [huv.rand]; omega)
    have rg : roundGates c = 2 * iswGates n + 3 * n + c.size := rfl
    refine ⟨ds, t, _, ?_, (huv.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) rfl, kt, lt, fun x a b h₁ h₂ => ?_,
      fun P O hP h => ?_⟩
    · rw [loop]
      exact (bind_run eu).trans ((bind_run ev).trans et)
    · rw [show i + (m + 1) = i + 1 + m by omega]
      apply vt x a b
      · rw [vv, total_keep hu hp.valid, h₁, ksP]
      · rw [total_keep hv ku.valid, gen_value _ hp.valid hg.valid lp lg room eu, h₁, h₂, ksG]
    obtain ⟨Q, R, cq, hq, hr', mq⟩ := split_region s u t P hP
    obtain ⟨A, B, ca, ha, hb, ma⟩ := split_region u v t R hr'
    obtain ⟨U, V, cU, cV, tt⟩ := st B O hb (by omega)
    obtain ⟨D, cd, tv⟩ := sv A U ha (by omega)
    obtain ⟨X, Y, cx, cy, tu⟩ := su Q V hq (by omega)
    have t₂ := KS.join_pick tv tt ma ku lu V Finset.Subset.rfl
    have t₁ := KS.join_pick tu t₂ mq hp lp D (by rw [Finset.union_comm])
    refine ⟨X ∪ D, Y, (Finset.card_union_le _ _).trans (by omega), by omega,
      (t₁.mono ?_ Finset.Subset.rfl).cast (by rw [Nat.succ_mul m]; omega)⟩
    rw [pick_union, Finset.union_right_comm]

end Masking.PINIConv.RefreshKS
