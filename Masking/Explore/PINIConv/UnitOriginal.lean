/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitTree
public import Masking.Explore.PINIConv.UnitRefresh

/-!
# Gate depth of the two trees that refresh both children
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Rows Env peak_le)
open Rec

variable {k N n m a b d : ℕ} {e : Env k N} {xs ys : List WireId}

/-- Restrict through a propagate update with an embedded refresh. -/
instance (base i : ℕ) (c : Rec.Circuit n k) (xs : List WireId) :
    Back (RefreshKS.prop (N := N) c base i xs) := by
  unfold RefreshKS.prop; infer_instance

/-- Restrict through all rounds with an embedded refresh. -/
instance (base i m : ℕ) (c : Rec.Circuit n k) (xs ys : List WireId) :
    Back (RefreshKS.loop (N := N) c base m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [RefreshKS.loop]; infer_instance
  | succ m ih => rw [RefreshKS.loop]; infer_instance

/-- Restrict through a propagate update with multiplication by ones. -/
instance (base i z o : ℕ) (xs : List WireId) :
    Back (ksPropM (k := k) (inputCount := N) base z o i xs) := by
  unfold ksPropM; infer_instance

/-- Restrict through the original prefix loop. -/
instance (base i m z o : ℕ) (xs ys : List WireId) :
    Back (ksLoopM (k := k) (inputCount := N) base z o m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [ksLoopM]; infer_instance
  | succ m ih => rw [ksLoopM]; infer_instance

private theorem xor_loop (m i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + (2*n+5)*(m+1) ≤ d) :
    Check e d (RefreshKS.loop (fullRefresh n k) e.base m i xs ys) (Last e n m a b) := by
  induction m generalizing i a b xs ys with
  | zero =>
    rw [RefreshKS.loop]
    simpa [Last] using gen (2^i) p g hn (d := d) (by simpa using hd)
  | succ m ih =>
    rw [RefreshKS.loop]
    rw [Nat.mul_succ] at hd
    refine (gen _ p g hn (by omega)).bind fun gs' g' => ?_
    obtain ⟨v,rv,lv,uv⟩ := g'
    have step : Check e d (RefreshKS.prop (fullRefresh n k) e.base (2^i) xs)
        (Range e n 0 (a+2*n+2)) := by
      unfold RefreshKS.prop
      refine (shifts _ p hn (by omega)).bind fun qs q => ?_
      refine ((refresh k _ hn).call q (by omega)).bind fun rs r => ?_
      obtain ⟨w,rw',_,uw⟩ := r
      exact (mul p rw' hn (d := d) (by omega)).post
        fun _ ⟨j,t,_,h⟩ => ⟨j,t,Nat.zero_le _,by omega⟩
    refine step.bind fun ps' p' => ?_
    obtain ⟨w,rw',_,uw⟩ := p'
    refine (ih (i+1) rw' rv (by omega)).post fun _ h => ?_
    obtain ⟨c,r,l,u⟩ := h
    unfold Last
    rw [Nat.mul_succ (n+2) (m+1),Nat.mul_succ (2*n+5) (m+1)]
    exact ⟨c,r,by omega,by omega⟩

private theorem original_prop {z o : ℕ} (hz : e.v z = 1) (ho : e.v o = 1) (i : ℕ)
    (p : Rows e n a xs) (hn : 0 < n) (hd : a+(2*n+5) ≤ d) :
    Check e d (ksPropM e.base z o i xs) (Range e n 0 (a+(2*n+5))) := by
  have ones : Rows e n 1 (onesShares z o xs.length) := by
    rw [p.len]
    cases n with
    | zero => omega
    | succ l =>
      have h : e.peak (List.replicate l z) ≤ 1 :=
        peak_le.mpr fun _ hj => by rw [List.eq_of_mem_replicate hj,hz]
      exact ⟨by simp [onesShares],by simp [onesShares,ho,max_eq_left h]⟩
  unfold ksPropM
  refine (shifts i p hn (by omega)).bind fun qs q => ?_
  refine (mul q ones hn (by omega)).bind fun rs r => ?_
  obtain ⟨j,t,_,u⟩ := r
  exact (mul p t hn (d := d) (by omega)).post
    fun _ ⟨l,r,_,v⟩ => ⟨l,r,Nat.zero_le _,by omega⟩

private theorem original_loop {z o : ℕ} (hz : e.v z = 1) (ho : e.v o = 1) (m i j : ℕ)
    (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + (2*n+5)*(m+1) ≤ d) :
    Check e d (do
      let pg ← ksLoopM e.base z o m i xs ys
      ksGenM e.base j pg.1 pg.2) (Last e n m a b) := by
  induction m generalizing i a b xs ys with
  | zero =>
    rw [ksLoopM,pure_bind]
    simpa [Last] using gen j p g hn (d := d) (by simpa using hd)
  | succ m ih =>
    rw [ksLoopM,bind_assoc]
    rw [Nat.mul_succ] at hd
    refine (gen _ p g hn (by omega)).bind fun gs' g' => ?_
    obtain ⟨v,rv,lv,uv⟩ := g'
    rw [bind_assoc]
    refine (original_prop hz ho i p hn (by omega)).bind fun ps' p' => ?_
    obtain ⟨w,rw',_,uw⟩ := p'
    refine (ih (2*i) rw' rv (by omega)).post fun _ h => ?_
    obtain ⟨c,r,l,u⟩ := h
    unfold Last
    rw [Nat.mul_succ (n+2) (m+1),Nat.mul_succ (2*n+5) (m+1)]
    exact ⟨c,r,by omega,by omega⟩

/-- Restrict through a child call and its expansion. -/
instance (base z n : ℕ) (c : Rec.Circuit m k) (xs : List WireId) :
    Back (expand (N := N) base z n c xs) := by unfold expand; infer_instance

private theorem padded {c : Rec.Circuit m k} {z l u : ℕ} (h : Cert c 0 l u)
    (hz : e.v z = 1) (x : Rows e m 0 xs) (hm : m ≤ n) (hn : 0 < n) (hd : u+n ≤ d) :
    Check e d (expand e.base z n c xs) (Range e n l (u+n)) := by
  unfold expand
  refine (h.call x (by omega)).bind fun ws w => ?_
  obtain ⟨p,r,lp,up⟩ := w
  obtain ⟨q,s,lq,uq⟩ := pad r hz hm
  exact ((refresh k _ hn).call s (d := d) (by omega)).post
    fun _ ⟨j,t,l',u'⟩ => ⟨j,t,by omega,by omega⟩

private theorem rec_cert {op : Adder k} (sound : op.Sound)
    (back : ∀ (N n base z : ℕ) (xs ys : List WireId), Back (op.add (N := N) n base z xs ys))
    (add : ∀ {N n a b z d : ℕ} {e : Env k N} {xs ys}, e.v z = 1 →
      Rows e n a xs → Rows e n b ys → 0 < n → max a b + upper n k ≤ d →
      Check e d (op.add n e.base z xs ys) (Range e n (max a b+lower n k) (max a b+upper n k)))
    (n : ℕ) : Cert (op.a2b n) 0 (low n k) (high n k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply certify (Adder.a2b_spec sound n).1
    intro e he h
    by_cases hn : 2 ≤ n
    · have l := ih (n/2) (by omega)
      have r := ih (n-n/2) (by omega)
      rw [Adder.a2bBody, dite_eq_left hn,(split k hn).1,(split k hn).2]
      have beforeMerge (z : WireId) (c : Rec.Circuit (n/2) k) (f : Rec.Circuit (n-n/2) k) :
          Back (op.merge (N := 1*n+recA2BRand n k) e.base z n c f (shareIds n 0)) := by
        unfold Adder.merge; infer_instance
      unfold Adder.node
      rw [← he]
      refine (const e _ (by omega)).bind fun z hz => ?_
      refine Check.bind (p := Range e n _ _) ?_ (fun ds hd => ret ⟨ds, rfl, hd⟩)
      unfold Adder.merge
      refine (padded l hz (h.take_zero (n/2) (by omega)) (n := n)
        (by omega) (by omega) (by omega)).bind fun us u => ?_
      obtain ⟨a,ra,la,ua⟩ := u
      refine (padded r hz (h.drop_zero (n/2)) (n := n)
        (by omega) (by omega) (by omega)).bind fun vs v => ?_
      obtain ⟨b,rb,lb,ub⟩ := v
      exact (add hz ra rb (by omega) (by omega)).post
        fun _ ⟨j,t,l',u'⟩ => ⟨j,t,by omega,by omega⟩
    rw [Adder.a2bBody,dite_eq_right hn,low,high,span,dite_eq_right hn,span,dite_eq_right hn]
    exact ret ⟨_,rfl,0,h,le_rfl,le_rfl⟩

/-- Both trees with two refreshed operands have the same interval as the direct trees. -/
theorem original_bounds (n k : ℕ) :
    Within (recA2B n k) ∧ Within (xorRecA2B n k) := by
  constructor
  · apply Cert.depth
    apply rec_cert (prefix_sound k) (by
      intros; simp only [prefixAdder,ksSecAddM,ksAddM]; infer_instance)
    intro N m a b z d e xs ys hz x y hm hd
    have h : max a b + 1 ≤ d := by unfold upper at hd; omega
    simp only [prefixAdder,ksSecAddM,ksAddM]
    refine (const e _ (by omega)).bind fun o ho => ?_
    let loop := fun ps gs => do
      let pg ← ksLoopM (k := k) (inputCount := N) e.base z o (ksRounds k-1) 1 ps gs
      ksGenM e.base (2^(ksRounds k-1)) pg.1 pg.2
    have back (ps gs) : Back (loop ps gs) := by unfold loop; infer_instance
    exact addition loop x y hm hd
      ((xors x y hm h).post fun _ r => ⟨_,r,Nat.zero_le _,le_rfl⟩)
      (fun p g q => original_loop hz ho _ _ _ p g hm
        (by rw [Nat.sub_add_cancel (one_le_ksRounds k)]; exact q))
  · apply Cert.depth
    apply rec_cert (xorRefreshAdder_sound k) (by
      intros; simp only [xorRefreshAdder,RefreshKS.add]; infer_instance)
    intro N m a b z d e xs ys _ x y hm hd
    have h : max a b + 1 ≤ d := by unfold upper at hd; omega
    exact addition (RefreshKS.loop (fullRefresh m k) e.base (ksRounds k-1) 0) x y hm hd
      ((xors x y hm h).post fun _ r => ⟨_,r,Nat.zero_le _,le_rfl⟩)
      (fun p g q => xor_loop _ _ p g hm
        (by rw [Nat.sub_add_cancel (one_le_ksRounds k)]; exact q))

end Masking.PINIConv.UnitDepth
