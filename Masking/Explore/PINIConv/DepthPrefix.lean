/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthRefresh

/-!
# Nonlinear depth of the prefix loop

A generate update adds one to the larger depth. The propagate
update adds one for XOR refresh and two for multiplication by the
constant sharing. The final round uses both running depths.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

open PINIJoined PINIModQ Rec

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId}

instance (base i : ℕ) (xs ys : List WireId) :
    Back (ksGenM (k := k) (inputCount := N) base i xs ys) := by
  unfold ksGenM; infer_instance

instance (base i : ℕ) (xs : List WireId) :
    Back (compactPropM (k := k) (N := N) base i xs) := by
  unfold compactPropM; infer_instance

instance (base i m : ℕ) (xs ys : List WireId) :
    Back (compactLoopM (k := k) (N := N) base m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [compactLoopM]; infer_instance
  | succ m ih => rw [compactLoopM]; infer_instance

instance (base i : ℕ) (c : Rec.Circuit n k) (xs : List WireId) :
    Back (RefreshKS.prop (N := N) c base i xs) := by
  unfold RefreshKS.prop; infer_instance

instance (base i m : ℕ) (c : Rec.Circuit n k) (xs ys : List WireId) :
    Back (RefreshKS.loop (N := N) c base m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [RefreshKS.loop]; infer_instance
  | succ m ih => rw [RefreshKS.loop]; infer_instance

instance (base i z o : ℕ) (xs : List WireId) :
    Back (ksPropM (k := k) (inputCount := N) base z o i xs) := by
  unfold ksPropM; infer_instance

instance (base i m z o : ℕ) (xs ys : List WireId) :
    Back (ksLoopM (k := k) (inputCount := N) base z o m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [ksLoopM]; infer_instance
  | succ m ih => rw [ksLoopM]; infer_instance

/-- A generate update adds one multiplication layer. -/
theorem gen (i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + 1 ≤ d) :
    Check e d (ksGenM e.base i xs ys) (Rows e n (max a b + 1)) := by
  unfold ksGenM
  refine (shifts i g (by omega)).bind fun hs h => ?_
  refine (mul p h hn hd).bind fun us u => ?_
  have q := xors g u (d := d) (by omega)
  rw [max_eq_right (show b ≤ max a b + 1 by omega)] at q
  exact q

/-- The compact loop adds one layer per round including the final update. -/
theorem compact_loop (m i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + m + 1 ≤ d) :
    Check e d (compactLoopM e.base m i xs ys) (Rows e n (max a b + m + 1)) := by
  induction m generalizing i a b xs ys with
  | zero => rw [compactLoopM]; exact gen i p g hn hd
  | succ m ih =>
    rw [compactLoopM]
    refine (gen i p g hn (by omega)).bind fun gs' g' => ?_
    have step : Check e d (compactPropM e.base i xs) (Rows e n (a + 1)) := by
      unfold compactPropM
      refine (shifts i p (by omega)).bind fun qs q => ?_
      refine (row_refresh q (by omega)).bind fun rs r => ?_
      simpa using mul p r hn (d := d) (by omega)
    refine step.bind fun ps' p' => ?_
    exact (ih (2 * i) p' g' (by omega)).post fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

/-- The loop with full XOR refresh adds one layer per round. -/
theorem refresh_loop (m i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + m + 1 ≤ d) :
    Check e d (RefreshKS.loop (fullRefresh n k) e.base m i xs ys)
      (Rows e n (max a b + m + 1)) := by
  induction m generalizing i a b xs ys with
  | zero => rw [RefreshKS.loop]; exact gen _ p g hn hd
  | succ m ih =>
    rw [RefreshKS.loop]
    refine (gen _ p g hn (by omega)).bind fun gs' g' => ?_
    have step : Check e d (RefreshKS.prop (fullRefresh n k) e.base (2 ^ i) xs)
        (Rows e n (a + 1)) := by
      unfold RefreshKS.prop
      refine (shifts _ p (by omega)).bind fun qs q => ?_
      refine ((refresh n k a).call q (by omega)).bind fun rs r => ?_
      simpa using mul p r hn (d := d) (by omega)
    refine step.bind fun ps' p' => ?_
    exact (ih (i + 1) p' g' (by omega)).post fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

private theorem two_step {z o : ℕ} (hz : e.v z = 0) (ho : e.v o = 0) (i : ℕ)
    (p : Rows e n a xs) (hn : 0 < n) (hd : a + 2 ≤ d) :
    Check e d (ksPropM e.base z o i xs) (Rows e n (a + 2)) := by
  have ones : Rows e n 0 (onesShares z o xs.length) := by
    rw [p.len]
    cases n with
    | zero => omega
    | succ l =>
      exact ⟨by simp [onesShares], Nat.eq_zero_of_le_zero (peak_le.mpr (by
        intro j hj
        rcases List.mem_cons.mp hj with h | h
        · rw [h, ho]
        · rw [List.eq_of_mem_replicate h, hz]))⟩
  unfold ksPropM
  refine (shifts i p (by omega)).bind fun qs q => ?_
  refine (mul q ones hn (by omega)).bind fun rs r => ?_
  exact (mul p r hn (d := d) (by omega)).post fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

private theorem original_loop {z o : ℕ} (hz : e.v z = 0) (ho : e.v o = 0) (m i : ℕ)
    (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max (a + 2*m) (b + m) ≤ d) :
    Check e d (ksLoopM e.base z o m i xs ys) (fun u => ∃ x y,
      Rows e n x u.1 ∧ Rows e n y u.2 ∧ max x y = max (a + 2*m) (b + m)) := by
  induction m generalizing i a b xs ys with
  | zero =>
    rw [ksLoopM]
    exact ret ⟨a, b, p, g, by simp⟩
  | succ m ih =>
    rw [ksLoopM]
    refine (gen i p g hn (by omega)).bind fun gs' g' => ?_
    refine (two_step hz ho i p hn (by omega)).bind fun ps' p' => ?_
    refine (ih (2*i) p' g' (by omega)).post ?_
    rintro u ⟨x,y,hx,hy,eq⟩
    exact ⟨x,y,hx,hy,by omega⟩

/-- Increment for addition with an ISW refresh of each shifted propagate word. -/
def original (k : ℕ) := max (ksRounds k + 1) (2 * ksRounds k - 1)

/-- Nonlinear layers of one addition using a pairwise XOR refresh. -/
def linear (k : ℕ) := ksRounds k + 1

private theorem finish (p : Rows e n a xs) (g : Rows e n b ys) (h : a ≤ b) (hd : b ≤ d) :
    Check e d (do let cs ← shlSharesM ys; xorSharesM xs cs) (Rows e n b) := by
  refine (shifts 1 g hd).bind fun cs c => ?_
  exact (xors p c (d := d) (by omega)).post fun _ hx => ⟨hx.len, hx.eq.trans (by omega)⟩

/-- Exact peak of addition with the multiplication refresh. -/
theorem original_add {z : ℕ} (hz : e.v z = 0) (x : Rows e n a xs) (y : Rows e n b ys)
    (hn : 0 < n) (hd : max a b + original k ≤ d) :
    Check e d (ksSecAddM e.base z xs ys) (Rows e n (max a b + original k)) := by
  unfold ksSecAddM ksAddM
  unfold original at *
  have := one_le_ksRounds k
  refine (const e _).bind fun o ho => ?_
  refine (xors x y (by omega)).bind fun ps p => ?_
  refine (mul x y hn (by omega)).bind fun gs g => ?_
  refine (original_loop hz ho _ 1 p g hn (by omega)).bind ?_
  rintro u ⟨r,s,pr,gs,eq⟩
  refine (gen _ pr gs hn (by omega)).bind fun ds g' => ?_
  exact (finish p g' (by omega) (d := d) (by omega)).post
    fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

/-- Exact peak of addition with the full XOR refresh. -/
theorem refresh_add (x : Rows e n a xs) (y : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + linear k ≤ d) :
    Check e d (RefreshKS.add (fullRefresh n k) e.base xs ys)
      (Rows e n (max a b + linear k)) := by
  unfold RefreshKS.add
  unfold linear at *
  have := one_le_ksRounds k
  refine (xors x y (by omega)).bind fun ps p => ?_
  refine (mul x y hn (by omega)).bind fun gs g => ?_
  refine (refresh_loop _ 0 p g hn (by omega)).bind fun ds g' => ?_
  exact (finish p g' (by omega) (d := d) (by omega)).post
    fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

/-- Exact peak of the compact adder used at direct splits. -/
theorem compact_add (x : Rows e n a xs) (y : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + linear k ≤ d) :
    Check e d (prefixM e.base xs ys) (Rows e n (max a b + linear k)) := by
  unfold prefixM
  unfold linear at *
  have := one_le_ksRounds k
  refine (xors x y (by omega)).bind fun ps p => ?_
  refine (mul x y hn (by omega)).bind fun gs g => ?_
  refine (compact_loop _ 1 p g hn (by omega)).bind fun ds g' => ?_
  exact (finish p g' (by omega) (d := d) (by omega)).post
    fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

end Masking.PINIConv.Depth
