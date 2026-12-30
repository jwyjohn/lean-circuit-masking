/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitCall
public import Masking.Explore.PINIJoined.PrefixBounds

/-!
# Depth bounds at the balanced splits

One root addition already costs at least the product of the share count
and the round count. The geometric decrease in row lengths bounds the
sum of the costs on a path.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_le)
open Rec

variable {k N n m a b l u : ℕ} {e : Env k N} {xs : List WireId}

/-- The maximum sum of charges on a path to a leaf. -/
def span (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if _ : 2 ≤ n then max (span f (n/2)) (span f (n-n/2)) + f n else 0
termination_by n
decreasing_by all_goals omega

/-- Charge the path of generate updates at each split. -/
def low (n k : ℕ) := span (fun m => lower m k) n

/-- Include the padding gate and a complete refresh on the longer child path. -/
def high (n k : ℕ) := span (fun m => m + upper m k) n

/-- A common interval for the depth of a balanced A2B circuit. -/
def Within (c : Rec.Circuit n k) :=
  low n k ≤ c.depth (fun _ => 1) ∧ c.depth (fun _ => 1) ≤ high n k

/-- Recurrences for the two endpoints of the interval. -/
theorem split (k : ℕ) (hn : 2 ≤ n) :
    low n k = max (low (n/2) k) (low (n-n/2) k) + lower n k ∧
    high n k = max (high (n/2) k) (high (n-n/2) k) + (n + upper n k) := by
  unfold low high
  constructor <;> rw [span,dite_eq_left hn]

/-- A padded vector keeps its original peak and adds at most one constant layer. -/
theorem pad {z : ℕ} (x : Rows e m a xs) (hz : e.v z = 1) (hm : m ≤ n) :
    Range e n a (a+1) (xs ++ List.replicate (n-m) z) := by
  have h : e.peak (List.replicate (n-m) z) ≤ 1 :=
    peak_le.mpr fun i hi => by rw [List.eq_of_mem_replicate hi, hz]
  exact ⟨_,⟨by simp [x.len,Nat.add_sub_of_le hm],rfl⟩,
    by rw [Depth.peak_append,x.eq]; omega,by rw [Depth.peak_append,x.eq]; omega⟩

/-- Restrict through the left subtree and its refresh. -/
instance (base z n : ℕ) (c : Rec.Circuit m k) (xs : List WireId) :
    Back (Direct.first (N := N) base z n c xs) := by unfold Direct.first; infer_instance

/-- Depth interval for the padded, refreshed left operand. -/
theorem first {c : Rec.Circuit m k} {z d : ℕ} (h : Cert c 0 l u)
    (hz : e.v z = 1) (x : Rows e m 0 xs) (hm : m ≤ n) (hn : 0 < n) (hd : u+n ≤ d) :
    Check e d (Direct.first e.base z n c xs) (Range e n l (u+n)) := by
  unfold Direct.first
  refine (h.call x (by omega)).bind fun ws w => ?_
  obtain ⟨p,r,lp,up⟩ := w
  obtain ⟨q,s,lq,uq⟩ := pad r hz hm
  exact (row_refresh s hn (d := d) (by omega)).post fun _ t => ⟨_,t,by omega,by omega⟩

/-- A certificate for either direct tree. -/
theorem direct_cert {op : Direct.Core k} (sound : op.Sound)
    (kind : op = Direct.dense k ∨ op = Direct.sparse k)
    (n : ℕ) : Cert (op.circuit n) 0 (low n k) (high n k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply certify (Direct.Core.spec sound n).1
    intro e he h
    by_cases hn : 2 ≤ n
    · have l := ih (n/2) (by omega)
      have r := ih (n-n/2) (by omega)
      rw [Direct.Core.body, dite_eq_left hn, (split k hn).1,(split k hn).2]
      have back (N base m : ℕ) (xs ys : List WireId) :
          Back (op.run (N := N) base m xs ys) := by
        rcases kind with rfl | rfl
        · unfold Direct.dense; infer_instance
        · unfold Direct.sparse; infer_instance
      have beforeMerge (z : WireId) (c : Rec.Circuit (n/2) k) (f : Rec.Circuit (n-n/2) k) :
          Back (op.merge (N := 1*n+piniRecA2BRand n k) e.base z n c f (shareIds n 0)) := by
        unfold Direct.Core.merge; infer_instance
      unfold Direct.Core.node
      rw [← he]
      refine (const e _ (by omega)).bind fun z hz => ?_
      refine Check.bind (p := Range e n _ _) ?_ (fun ds hd => ret ⟨ds, rfl, hd⟩)
      unfold Direct.Core.merge
      refine (first l hz (h.take_zero (n/2) (by omega)) (n := n)
        (by omega) (by omega) (by omega)).bind fun us u => ?_
      obtain ⟨a,ra,la,ua⟩ := u
      refine (r.call (h.drop_zero (n/2)) (by omega)).bind fun vs v => ?_
      obtain ⟨b,rb,lb,ub⟩ := v
      have one : e.peak (List.replicate (n/2) z) ≤ 1 :=
        peak_le.mpr fun i hi => by rw [List.eq_of_mem_replicate hi,hz]
      have y : Rows e n (max (e.peak (List.replicate (n/2) z)) b)
          (List.replicate (n/2) z ++ vs) :=
        ⟨by rw [List.length_append, List.length_replicate, rb.len]; omega,
          by rw [Depth.peak_append,rb.eq]⟩
      refine (direct kind (n/2) (by omega) ra y (by omega)).post fun _ t => ?_
      obtain ⟨c,rc,lc,uc⟩ := t
      exact ⟨c,rc,by omega,by omega⟩
    rw [Direct.Core.body,dite_eq_right hn,low,high,span,dite_eq_right hn,span,dite_eq_right hn]
    exact ret ⟨_,rfl,0,h,le_rfl,le_rfl⟩

/-- Both direct trees satisfy the same depth recurrences for the endpoints. -/
theorem direct_bounds (n k : ℕ) :
    Within (piniRecA2B n k) ∧ Within (sparseRecA2B n k) :=
  ⟨(direct_cert (Direct.dense_sound k) (.inl rfl) n).depth,
   (direct_cert (Direct.sparse_sound k) (.inr rfl) n).depth⟩

/-- One addition dominates the product of shares and rounds. -/
theorem low_ge (k : ℕ) (hn : 2 ≤ n) : n * ksRounds k ≤ low n k := by
  rw [(split k hn).1, lower,Nat.mul_succ,Nat.add_mul]
  omega

/-- The full charge of one internal node is at most nine stages per share and round. -/
theorem local_upper (k : ℕ) (hn : 2 ≤ n) : n + upper n k ≤ 9*n*ksRounds k := by
  unfold upper
  have h := one_le_ksRounds k
  calc
    _ ≤ (2*n+4)*ksRounds k + (2*n+5)*ksRounds k := by
      have := Nat.mul_le_mul_left (2*n+4) h
      omega
    _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-- The length of a path is bounded by the geometric sum of its row lengths. -/
theorem high_le (n k : ℕ) : high n k ≤ 27*(n-1)*ksRounds k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [(split k hn).2]
      refine (Nat.add_le_add (max_le_max (ih (n/2) (by omega)) (ih (n-n/2) (by omega)))
        (local_upper k hn)).trans ?_
      rw [max_eq_right (Nat.mul_le_mul_right _ (by omega)),← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [high,span,dite_eq_right hn]
    exact Nat.zero_le _

/-- Two-sided bounds in terms of the real round count. -/
theorem Within.bounds {c : Rec.Circuit n k} (h : Within c) (hn : 2 ≤ n) :
    n*ksRounds k ≤ c.depth (fun _ => 1) ∧ c.depth (fun _ => 1) ≤ 27*(n-1)*ksRounds k :=
  ⟨(low_ge k hn).trans h.1,h.2.trans (high_le n k)⟩

end Masking.PINIConv.UnitDepth
