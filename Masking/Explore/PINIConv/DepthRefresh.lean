/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthCall

/-!
# Depth of a pairwise XOR refresh

Every pair preserves the depth at both positions. This holds also
when the refresh follows a computation with unequal input depths.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

variable {k N n a d : ℕ} {e : Env k N} {xs : List WireId}

instance (base i m : ℕ) (xs : List WireId) :
    Back (fullRefreshInnerM (k := k) (inputCount := N) base i m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshInnerM]; infer_instance
  | succ m ih => rw [fullRefreshInnerM]; infer_instance

instance (base m : ℕ) (xs : List WireId) :
    Back (fullRefreshOuterM (k := k) (inputCount := N) base m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshOuterM]; infer_instance
  | succ m ih => rw [fullRefreshOuterM]; infer_instance

private theorem set_eq (xs : List WireId) {i : ℕ} (hi : i < xs.length) {w : WireId}
    (hw : e.v w = e.v xs[i]) : (xs.set i w).map e.v = xs.map e.v := by
  rw [List.map_set, hw, ← List.getElem_map (f := e.v) (h := by simpa using hi),
    List.set_getElem_self]

private theorem inner (h : Rows e n a xs) (hd : a ≤ d) (i m : ℕ) (hi : i < n) (hm : m ≤ n) :
    Check e d (fullRefreshInnerM e.base i m xs) (Rows e n a) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshInnerM]; exact ret h
  | succ m ih =>
    let j := xs.length - (m + 1)
    have hj : j < xs.length := by unfold j; rw [h.len]; omega
    have li := hi.trans_eq h.len.symm
    rw [fullRefreshInnerM]
    refine (fresh e).bind fun r hr => ?_
    refine (get e xs i li).bind fun x hx => ?_
    refine (xor e x r (by rw [hx, hr, max_eq_left (Nat.zero_le _)]; exact
      (h.le (List.getElem_mem li)).trans hd)).bind fun u hu => ?_
    refine (get e xs j hj).bind fun y hy => ?_
    refine (xor e y r (by rw [hy, hr, max_eq_left (Nat.zero_le _)]; exact
      (h.le (List.getElem_mem hj)).trans hd)).bind fun v hv => ?_
    rw [hx, hr, max_eq_left (Nat.zero_le _)] at hu
    rw [hy, hr, max_eq_left (Nat.zero_le _)] at hv
    have eq : ((xs.set i u).set j v).map e.v = xs.map e.v := by
      rw [List.map_set, set_eq xs li hu, ← List.map_set, set_eq xs hj hv]
    apply ih _ (by omega)
    refine ⟨by simp [h.len], ?_⟩
    have peakEq := congrArg (List.foldr max 0) eq
    rw [List.foldr_map, List.foldr_map] at peakEq
    exact peakEq.trans h.eq

private theorem outer (h : Rows e n a xs) (hd : a ≤ d) (m : ℕ) (hm : m ≤ n) :
    Check e d (fullRefreshOuterM e.base m xs) (Rows e n a) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshOuterM]; exact ret h
  | succ m ih =>
    rw [fullRefreshOuterM]
    refine (inner h hd (xs.length - (m + 1)) m (by rw [h.len]; omega) (by omega)).bind
      fun ys hy => ih hy (by omega)

/-- Inlining the pairwise refresh does not change nonlinear depth. -/
theorem refresh (n k a : ℕ) : Cert (fullRefresh n k) a a := by
  apply certify (fullRefresh_buildOk n k)
  intro e he h
  unfold fullRefreshBody fullRefreshM
  rw [← he]
  exact (outer h le_rfl _ h.len.le).bind fun ys hy => ret ⟨ys, rfl, hy⟩

end Masking.PINIConv.Depth
