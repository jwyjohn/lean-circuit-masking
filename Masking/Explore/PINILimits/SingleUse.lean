/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Uses
import Masking.Explore.PINIConv.TwoShare

/-!
# A random port used just once

A single occurrence as an output contradicts cancellation. A single
occurrence at a gate lets the random word replace the gate. Change that
coordinate by inverting the operation on the other argument. Surjectivity
preserves each required zero witness.
-/

@[expose] public section

namespace Masking.PINILimits.Uses

open TwoBits Multiset

variable {k m : ℕ} {d : Bool} {S U : Multiset (V k m)} {L : List (Gate k m)}
  {P : V k m → Prop} {i : Fin m}

private abbrev Tape (k m : ℕ) := Fin m → BitVec k
private abbrev Change (k m : ℕ) := BitVec k → BitVec k → Tape k m → Tape k m
private def pull (e : Change k m) (f : V k m) : V k m := fun x y t => f x y (e x y t)

private theorem changeTape (h : Net d S U L) (e : Change k m)
    (hs : ∀ x y, Function.Surjective (e x y)) :
    Can d L.length (fun f => ∃ x ∈ S, pull e x = f) := by
  induction h with
  | done x y h =>
    refine ⟨_,_,_,.done (pull e x) (pull e y) (fun u v t => h u v (e u v t)),le_rfl,?_⟩
    simp only [forall_mem_cons]
    exact ⟨⟨_,by simp,rfl⟩,⟨_,by simp,rfl⟩,by simp⟩
  | dup _ ih =>
    exact ih.mono le_rfl fun f ⟨z,hz,he⟩ => ⟨z,by simpa using hz,he⟩
  | @step o x y S U L h _ ih =>
    apply Can.gate o (x := pull e x) (y := pull e y) ⟨x,by simp,rfl⟩ ⟨y,by simp,rfl⟩
    · change Good (pull e (val (o,x,y)))
      rcases h with h | h
      · left
        intro u v t w
        obtain ⟨q,hq⟩ := h u v (e u v t) w
        obtain ⟨s,he⟩ := hs u w q
        exact ⟨s,by unfold pull; rw [he,hq]⟩
      · right
        intro v u t w
        obtain ⟨q,hq⟩ := h v u (e u v t) w
        obtain ⟨s,he⟩ := hs w v q
        exact ⟨s,by unfold pull; rw [he,hq]⟩
    apply ih.mono le_rfl
    rintro _ ⟨z,hz,rfl⟩
    rcases mem_cons.mp hz with rfl | hz
    · exact .inr rfl
    · exact .inl ⟨z,by simp [hz],rfl⟩

private def Fixed (i : Fin m) (f : V k m) :=
  ∀ x y t w, f x y (Function.update t i w) = f x y t

private theorem Fixed.gate {x y : V k m} (o : Fin 3) (hx : Fixed i x) (hy : Fixed i y) :
    Fixed i (val (o,x,y)) := by
  intro u v t w
  simp only [val,hx u v t w,hy u v t w]

private theorem cancel {x : V k m} (h : Net d (x ::ₘ S) U L)
    (hr : P (r i)) (hs : ∀ z ∈ S, P z ∧ Fixed i z)
    (hf : ∀ u v t, Function.Bijective (fun w => x u v (Function.update t i w))) :
    Can d L.length P := by
  let e : Change k m := fun u v t =>
    Function.update t i (Function.invFun (fun w => x u v (Function.update t i w)) (t i))
  have he (u v t) : x u v (e u v t) = t i :=
    Function.rightInverse_invFun (hf u v t).2 _
  have onto (u v) : Function.Surjective (e u v) := by
    intro t
    let q := Function.update t i (x u v t)
    refine ⟨q,?_⟩
    have hq : x u v (e u v q) = x u v t := by rw [he]; simp [q]
    have ha : Function.update q i (t i) = t := by simp [q]
    have hi := (hf u v q).1 (hq.trans (congrArg (x u v) ha.symm))
    exact (congrArg (Function.update q i) hi).trans ha
  apply (changeTape h e onto).mono le_rfl
  rintro _ ⟨z,hz,rfl⟩
  rcases mem_cons.mp hz with rfl | hz
  · rwa [show pull e z = r i from funext fun u => funext fun v => funext (he u v)]
  rw [show pull e z = z from funext fun u => funext fun v => funext fun t => (hs z hz).2 u v t _]
  exact (hs z hz).1

private theorem bij (o : Fin 3) (z : BitVec k) :
    Function.Bijective (fun w => op o w z) ∧ Function.Bijective (op o z) := by
  fin_cases o
  · exact ⟨PINIConv.xor_right_bijective _,PINIConv.xor_left_bijective _⟩
  · exact ⟨(Equiv.addRight z).bijective,(Equiv.addLeft z).bijective⟩
  · exact ⟨(Equiv.subRight z).bijective,(Equiv.subLeft z).bijective⟩

private theorem out (hk : 1 ≤ k) {x : V k m} (hx : Fixed i x)
    (he : ∀ u v t, join d (r i u v t) (x u v t) = join (!d) u v) : False := by
  have h := (he 0 0 (Function.update 0 i 1)).trans (he 0 0 0).symm
  rw [hx] at h
  cases d
  · apply one_ne_zero_bitVec hk
    exact add_right_cancel (by simpa only [TwoBits.join, r, Function.update_self,
      Pi.zero_apply, Bool.false_eq_true, ite_false] using h)
  · apply one_ne_zero_bitVec hk
    apply (PINIConv.xor_right_bijective (x 0 0 0)).1
    simpa only [TwoBits.join,r,Function.update_self,Pi.zero_apply,ite_true] using h

private theorem remove (hk : 1 ≤ k) (h : Net d S U L)
    (hP : ∀ z ∈ S, P z) (hu : r i ∉ U)
    (ht : ∃ T, S = r i ::ₘ T ∧ ∀ z ∈ T, Fixed i z) :
    ∃ n < L.length, Can d n P := by
  induction h generalizing P with
  | done x y h =>
    obtain ⟨T,e,hT⟩ := ht
    rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩ | ⟨_,W,eq,rfl⟩
    · exact (out hk (hT y (by simp)) h).elim
    obtain ⟨rfl,rfl⟩ := (singleton_eq_cons_iff _).mp (by simpa using eq)
    apply (out (d := d) hk (hT x (mem_cons_self _ _)) _).elim
    intro u v t
    have q := h u v t
    cases d <;> simpa [TwoBits.join,add_comm,BitVec.xor_comm] using q
  | @dup x S U L h ih =>
    obtain ⟨T,e,hT⟩ := ht
    rcases cons_eq_cons.mp e with ⟨rfl,_⟩ | ⟨_,W,rfl,rfl⟩
    · exact (hu (mem_cons_self _ _)).elim
    apply ih (P := P) (by simpa only [forall_mem_cons,and_self_left] using hP)
      (fun h => hu (mem_cons_of_mem h))
    refine ⟨x ::ₘ x ::ₘ W,?_,?_⟩
    · rw [cons_swap x (r i) W, cons_swap x (r i)]
    · simp only [forall_mem_cons] at hT ⊢
      exact ⟨hT.1,hT⟩
  | @step o x y S U L hs h ih =>
    obtain ⟨T,e,hT⟩ := ht
    simp only [forall_mem_cons] at hP
    rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩ | ⟨_,W,eq,rfl⟩
    · simp only [forall_mem_cons] at hT
      refine ⟨L.length,by simp,cancel h hP.1 (fun z hz => ⟨hP.2.2 z hz,hT.2 z hz⟩) ?_⟩
      intro u v t
      simpa [val,r,hT.1 u v t] using (bij o (y u v t)).1
    rcases cons_eq_cons.mp eq with ⟨rfl,rfl⟩ | ⟨_,A,rfl,rfl⟩
    · simp only [forall_mem_cons] at hT
      refine ⟨L.length,by simp,cancel h hP.2.1 (fun z hz => ⟨hP.2.2 z hz,hT.2 z hz⟩) ?_⟩
      intro u v t
      simpa [val,r,hT.1 u v t] using (bij o (x u v t)).2
    simp only [forall_mem_cons] at hT
    obtain ⟨n,hn,hc⟩ := ih (P := fun z => P z ∨ z = val (o,x,y))
      (by intro z hz; exact (mem_cons.mp hz).symm.imp (hP.2.2 z) id)
      hu ⟨val (o,x,y) ::ₘ A,cons_swap _ _ _,by
        simp only [forall_mem_cons]
        exact ⟨Fixed.gate o hT.1 hT.2.1,hT.2.2⟩⟩
    exact ⟨n+1,by simpa using hn,Can.gate o hP.1 hP.2.1 hs hc⟩

/-- Every random word in a shortest continuation needs at least two slots. -/
theorem twice (hk : 1 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (hmin : ∀ n < L.length, ¬ Can d n (Raw (k := k) (m := m))) (hi : r i ∈ S) :
    r i ::ₘ r i ::ₘ 0 ≤ S + U := by
  classical
  obtain ⟨T,rfl⟩ := exists_cons_of_mem hi
  rw [cons_add,cons_le_cons_iff]
  suffices r i ∈ T + U by simpa using this
  by_contra hn
  rw [mem_add,not_or] at hn
  obtain ⟨n,hl,hc⟩ := remove hk h hr hn.2 ⟨T,rfl,by
    intro z hz
    rcases hr z (mem_cons_of_mem hz) with rfl | rfl | ⟨j,rfl⟩
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    have hij : j ≠ i := by rintro rfl; exact hn.1 hz
    exact fun _ _ _ _ => Function.update_of_ne hij _ _⟩
  exact hmin n hl hc

end Masking.PINILimits.Uses
