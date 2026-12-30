/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthPrefix

/-!
# Depth of the four balanced A2B programs

At a split both child inputs have zero depth. The two halves can
therefore run at the same time. Padding and the pair refresh preserve
the maximum before the addition.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Depth

open Rec PINIJoined PINIModQ

variable {k N n m a b d : ℕ} {e : Env k N} {xs ys : List WireId}

/-- The depth recurrence on the two halves, for any fixed node increment. -/
theorem midpoint (d : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 n * d = max (Nat.clog 2 (n/2) * d) (Nat.clog 2 (n - n/2) * d) + d := by
  have le := Nat.clog_mono_right 2 (show n/2 ≤ n - n/2 by omega)
  rw [max_eq_right (Nat.mul_le_mul_right d le), Nat.clog_of_two_le (by decide) hn,
    show (n + 2 - 1) / 2 = n - n/2 by omega, Nat.succ_mul]

instance (base z n : ℕ) (c : Rec.Circuit m k) (xs : List WireId) :
    Back (expand (N := N) base z n c xs) := by unfold expand; infer_instance

instance (base z n : ℕ) (c : Rec.Circuit m k) (xs : List WireId) :
    Back (Direct.first (N := N) base z n c xs) := by unfold Direct.first; infer_instance

instance (base : ℕ) (xs ys : List WireId) :
    Back (prefixM (k := k) (N := N) base xs ys) := by
  unfold prefixM; infer_instance

instance (m : ℕ) (xs ys : List WireId) :
    Back (Direct.propagate (k := k) (N := N) m xs ys) := by
  unfold Direct.propagate; infer_instance

private theorem padded {c : Rec.Circuit m k} {z : ℕ} (h : Cert c 0 a)
    (hz : e.v z = 0) (x : Rows e m 0 xs) (hm : m ≤ n) (hd : a ≤ d) :
    Check e d (expand e.base z n c xs) (Rows e n a) := by
  unfold expand
  refine (h.call x hd).bind fun ws w => ?_
  have q := w.pad hz (n - m)
  rw [Nat.add_sub_of_le hm] at q
  exact (refresh n k a).call q hd

/-- The padded and refreshed left child retains the peak of its original outputs. -/
theorem first {c : Rec.Circuit m k} {z : ℕ} (h : Cert c 0 a)
    (hz : e.v z = 0) (x : Rows e m 0 xs) (hm : m ≤ n) (hd : a ≤ d) :
    Check e d (Direct.first e.base z n c xs) (Rows e n a) := by
  unfold Direct.first
  refine (h.call x hd).bind fun ws w => ?_
  have q := w.pad hz (n - m)
  rw [Nat.add_sub_of_le hm] at q
  exact row_refresh q hd

private theorem aliased (m : ℕ) (x : Rows e n a xs) (y : Rows e n b ys)
    (hy : e.peak (ys.drop m) = b) (hd : max a b ≤ d) :
    Check e d (Direct.propagate m xs ys) (Rows e n (max a b)) := by
  have eq : max (e.peak (xs.take m)) (e.peak (xs.drop m)) = a := by
    rw [← peak_append, List.take_append_drop, x.eq]
  have X : Rows e (n-m) (e.peak (xs.drop m)) (xs.drop m) := ⟨by simp [x.len],rfl⟩
  have Y : Rows e (n-m) b (ys.drop m) := ⟨by simp [y.len],hy⟩
  unfold Direct.propagate
  refine (xors X Y (by omega)).bind fun zs z => ?_
  exact ret ⟨by rw [List.length_append, List.length_take, x.len, z.len]; omega,
    by rw [peak_append, z.eq, ← max_assoc, eq]⟩

private theorem sparse_add (m : ℕ) (x : Rows e n a xs) (y : Rows e n b ys)
    (hy : e.peak (ys.drop m) = b) (hn : 0 < n) (hd : max a b + linear k ≤ d) :
    Check e d ((Direct.sparse k).run e.base m xs ys) (Rows e n (max a b + linear k)) := by
  unfold linear at *
  have := one_le_ksRounds k
  dsimp only [Direct.sparse]
  refine (aliased m x y hy (by omega)).bind fun ps p => ?_
  refine (mul x y hn (by omega)).bind fun gs g => ?_
  refine (compact_loop _ 1 p g hn (by omega)).bind fun ds g' => ?_
  refine (shifts 1 g' (by omega)).bind fun cs c => ?_
  exact (xors p c (d := d) (by omega)).post fun _ h => ⟨h.len, h.eq.trans (by omega)⟩

private theorem rec_cert {op : Adder k} (sound : op.Sound) (q : ℕ)
    (back : ∀ (N n base z : ℕ) (xs ys : List WireId), Back (op.add (N := N) n base z xs ys))
    (add : ∀ {N n a b z : ℕ} {e : Env k N} {xs ys}, e.v z = 0 →
      Rows e n a xs → Rows e n b ys → 0 < n →
      Check e (max a b + q) (op.add n e.base z xs ys) (Rows e n (max a b + q))) (n : ℕ) :
    Cert (op.a2b n) 0 (Nat.clog 2 n * q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply certify (Adder.a2b_spec sound n).1
    intro e he h
    by_cases hn : 2 ≤ n
    · have l := ih (n/2) (by omega)
      have r := ih (n-n/2) (by omega)
      rw [Adder.a2bBody, dite_eq_left hn, midpoint q hn]
      have := back
      have beforeMerge (z : WireId) (c : Rec.Circuit (n/2) k) (f : Rec.Circuit (n-n/2) k) :
          Back (op.merge (N := 1*n+recA2BRand n k) e.base z n c f (shareIds n 0)) := by
        unfold Adder.merge; infer_instance
      unfold Adder.node
      rw [← he]
      refine (const e _).bind fun z hz => ?_
      have ha := h.take_zero (n/2) (by omega)
      have hb := h.drop_zero (n/2)
      refine Check.bind (p := Rows e n _) ?_ (fun ds hd => ret ⟨ds, rfl, hd⟩)
      unfold Adder.merge
      refine (padded l hz ha (n := n) (by omega) (by omega)).bind fun us u => ?_
      refine (padded r hz hb (n := n) (by omega) (by omega)).bind fun vs v => ?_
      exact add hz u v (by omega)
    rw [Adder.a2bBody, dite_eq_right hn, Nat.clog_of_right_le_one (by omega), Nat.zero_mul]
    exact ret ⟨_, rfl, h⟩

private theorem direct_cert {op : Direct.Core k} (sound : op.Sound)
    (back : ∀ (N base m : ℕ) (xs ys : List WireId), Back (op.run (N := N) base m xs ys))
    (add : ∀ {N n a b : ℕ} {e : Env k N} {xs ys} (m : ℕ),
      Rows e n a xs → Rows e n b ys → e.peak (ys.drop m) = b → 0 < n →
      Check e (max a b + linear k) (op.run e.base m xs ys) (Rows e n (max a b + linear k)))
    (n : ℕ) : Cert (op.circuit n) 0 (Nat.clog 2 n * linear k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply certify (Direct.Core.spec sound n).1
    intro e he h
    by_cases hn : 2 ≤ n
    · have l := ih (n/2) (by omega)
      have r := ih (n-n/2) (by omega)
      rw [Direct.Core.body, dite_eq_left hn, midpoint (linear k) hn]
      have := back
      have beforeMerge (z : WireId) (c : Rec.Circuit (n/2) k) (f : Rec.Circuit (n-n/2) k) :
          Back (op.merge (N := 1*n+piniRecA2BRand n k) e.base z n c f (shareIds n 0)) := by
        unfold Direct.Core.merge; infer_instance
      unfold Direct.Core.node
      rw [← he]
      refine (const e _).bind fun z hz => ?_
      refine Check.bind (p := Rows e n _) ?_ (fun ds hd => ret ⟨ds, rfl, hd⟩)
      unfold Direct.Core.merge
      refine (first l hz (h.take_zero (n/2) (by omega)) (n := n)
        (by omega) (by omega)).bind fun us u => ?_
      refine (r.call (h.drop_zero (n/2)) (by omega)).bind fun vs v => ?_
      have zero : e.peak (List.replicate (n/2) z) = 0 := Nat.eq_zero_of_le_zero
        (peak_le.mpr fun i hi => by rw [List.eq_of_mem_replicate hi, hz])
      have pad : Rows e n (Nat.clog 2 (n-n/2) * linear k) (List.replicate (n/2) z ++ vs) :=
        ⟨by rw [List.length_append, List.length_replicate, v.len]; omega,
          by simp [zero,v.eq]⟩
      exact add (n/2) u pad (by simpa using v.eq) (by omega)
    rw [Direct.Core.body, dite_eq_right hn, Nat.clog_of_right_le_one (by omega), Nat.zero_mul]
    exact ret ⟨_, rfl, h⟩

/-- Exact depth certificate for the direct mask conversion. -/
theorem dense_cert (n k : ℕ) : Cert (piniRecA2B n k) 0 (Nat.clog 2 n * linear k) :=
  direct_cert (Direct.dense_sound k) (by intros; unfold Direct.dense; infer_instance)
    (fun _ x y _ hn => compact_add x y hn le_rfl) n

end Depth

open Depth

/-- Balanced tree with multiplication refresh. -/
theorem recA2B_nonlinearDepth (n k : ℕ) :
    (recA2B n k).depth nonlinearCost = Nat.clog 2 n * original k :=
  (Depth.rec_cert (Rec.prefix_sound k) (original k) (by
    intros; simp only [Rec.prefixAdder, ksSecAddM, ksAddM]; infer_instance)
    (fun hz x y hn => original_add hz x y hn le_rfl) n).depth

/-- Balanced tree with pairwise refresh of the shifted word. -/
theorem xorRecA2B_nonlinearDepth (n k : ℕ) :
    (xorRecA2B n k).depth nonlinearCost = Nat.clog 2 n * linear k :=
  (Depth.rec_cert (xorRefreshAdder_sound k) (linear k) (by
    intros; simp only [xorRefreshAdder, RefreshKS.add]; infer_instance)
    (fun _ x y hn => refresh_add x y hn le_rfl) n).depth

/-- Direct tree with a dense initial XOR. -/
theorem piniRecA2B_nonlinearDepth (n k : ℕ) :
    (piniRecA2B n k).depth nonlinearCost = Nat.clog 2 n * linear k :=
  (dense_cert n k).depth

/-- Reusing the zero-prefix aliases preserves nonlinear depth. -/
theorem sparseRecA2B_nonlinearDepth (n k : ℕ) :
    (sparseRecA2B n k).depth nonlinearCost = Nat.clog 2 n * linear k :=
  (Depth.direct_cert (Direct.sparse_sound k) (by
    intros; simp only [Direct.sparse]; infer_instance)
    (fun m x y hy hn => Depth.sparse_add m x y hy hn le_rfl) n).depth

end Masking.PINIConv
