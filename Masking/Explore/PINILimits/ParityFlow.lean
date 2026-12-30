/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.SingleUse
public import Masking.Explore.PINILimits.Four

/-!
# Parity accounting in short binary programs

For each input bit the low bit of every wire is linear. A gate
cancelling two occurrences of that bit uses two slots. A duplicate
contributes an extra copy to the starting multiset.
-/

@[expose] public section

namespace Masking.PINILimits.Uses

open Multiset

variable {k m : ℕ} {d : Bool} {S U : Multiset (V k m)} {L : List (Gate k m)}
  {i j : Fin m}

private theorem Net.congr (h : Net d S U L) {x y x' y' : BitVec k}
    {t t' : Fin m → BitVec k} (he : ∀ z ∈ S, z x y t = z x' y' t') :
    TwoBits.join (!d) x y = TwoBits.join (!d) x' y' := by
  induction h with
  | done f g h =>
    rw [← h x y t,← h x' y' t',he f (by simp),he g (by simp)]
  | dup _ ih => exact ih fun z hz => he z (by simpa using hz)
  | step o _ _ ih =>
    apply ih
    simp only [forall_mem_cons] at he ⊢
    exact ⟨by simp only [val,he.1,he.2.1],he.2.2⟩

private theorem shares (hk : 1 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z) :
    a ∈ S ∧ b ∈ S := by
  have bad : TwoBits.join (!d) (1 : BitVec k) 0 ≠ TwoBits.join (!d) 0 0 ∧
      TwoBits.join (!d) (0 : BitVec k) 1 ≠ TwoBits.join (!d) 0 0 := by
    cases d <;> simpa [TwoBits.join] using one_ne_zero_bitVec hk
  constructor
  · by_contra hn
    apply bad.1
    apply h.congr (t := 0) (t' := 0)
    intro z hz
    rcases (hr z hz).resolve_left (by rintro rfl; exact hn hz) with rfl | ⟨_,rfl⟩ <;> rfl
  · by_contra hn
    apply bad.2
    apply h.congr (t := 0) (t' := 0)
    intro z hz
    rcases hr z hz with rfl | rfl | ⟨_,rfl⟩
    · rfl
    · exact (hn hz).elim
    · rfl

/-- Mass of a multiset under an arbitrary natural weight. -/
def mass (f : V k m → ℕ) (S : Multiset (V k m)) := (S.map f).sum

/-- Charge for a gate under a subadditive weight. -/
def loss (f : V k m → ℕ) (l : Gate k m) := f l.2.1 + f l.2.2 - f (val l)

/-- Arguments lost at gates cannot cost more than the supplied slots. -/
theorem Net.budget (h : Net d S U L) (f : V k m → ℕ)
    (hf : ∀ l ∈ L, f (val l) ≤ f l.2.1 + f l.2.2) :
    (L.map (loss f)).sum ≤ mass f (S + U) := by
  induction h with
  | done => simp
  | dup _ ih =>
    simpa [mass,add_assoc,add_left_comm,add_comm] using ih hf
  | @step o x y S U L _ _ ih =>
    have hz := hf _ List.mem_cons_self
    specialize ih (fun l hl => hf l (List.mem_cons_of_mem _ hl))
    simp only [mass,cons_add,map_cons,sum_cons,List.map_cons,List.sum_cons,loss] at hz ih ⊢
    omega

/-- Properties preserved at every gate hold for every computed and repeated value. -/
theorem Net.all (h : Net d S U L) (P : V k m → Prop) (hP : ∀ z ∈ S, P z)
    (step : ∀ l ∈ L, Good (val l) → P l.2.1 → P l.2.2 → P (val l)) :
    (∀ z ∈ U, P z) ∧ ∀ l ∈ L, P (val l) := by
  induction h with
  | done => simp
  | @dup x S U L _ ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => hP z (by simpa using hz)) step
    exact ⟨forall_mem_cons.mpr ⟨hP _ (mem_cons_self ..),h₁⟩,h₂⟩
  | @step o x y S U L hs _ ih =>
    simp only [forall_mem_cons] at hP
    have hz := step _ List.mem_cons_self hs hP.1 hP.2.1
    obtain ⟨h₁,h₂⟩ := ih (forall_mem_cons.mpr ⟨hz,hP.2.2⟩)
      (fun l hl => step l (List.mem_cons_of_mem _ hl))
    exact ⟨h₁,List.forall_mem_cons.mpr ⟨hz,h₂⟩⟩

/-- Low bit at a fixed input. -/
def bit (x y : BitVec k) (t : Fin m → BitVec k) (z : V k m) := par (z x y t)

/-- All three operations give the XOR of the low bits. -/
theorem gate_bit (x y : BitVec k) (t : Fin m → BitVec k) (l : Gate k m) :
    bit x y t (val l) = (bit x y t l.2.1 ^^ bit x y t l.2.2) := by
  obtain ⟨o,f,g⟩ := l
  fin_cases o <;> simp [bit,val,op,par_add,par_xor,par_sub]

private theorem parity (h : Net d S U L) (x y : BitVec k) (t : Fin m → BitVec k) :
    mass (fun z => (bit x y t z).toNat) (S + U) % 2 = (par x ^^ par y).toNat := by
  have law (u v : Bool) (n : ℕ) :
      (u.toNat + (v.toNat + n)) % 2 = ((u ^^ v).toNat + n) % 2 := by
    cases u <;> cases v <;> simp
    omega
  induction h with
  | done f g h =>
    have he : (bit x y t f ^^ bit x y t g) = (par x ^^ par y) := by
      have e := congrArg par (h x y t)
      cases d <;> simpa [bit,TwoBits.join,par_add,par_xor] using e
    simp only [mass,add_zero,map_cons,map_zero,sum_cons,sum_zero,← he]
    cases bit x y t f <;> cases bit x y t g <;> decide
  | dup _ ih => simpa [mass,add_assoc,add_left_comm,add_comm] using ih
  | step o _ _ ih =>
    simp only [mass,cons_add,map_cons,sum_cons,gate_bit] at ih ⊢
    rw [law,ih]

/-- Two random words and the two shares occupy six slots. -/
def six (i j : Fin m) : Multiset (V k m) :=
  a ::ₘ b ::ₘ r i ::ₘ r i ::ₘ r j ::ₘ r j ::ₘ 0

/-- One has low bit one at positive width. -/
theorem par_one (hk : 1 ≤ k) : par (1 : BitVec k) = true := by
  simp [par,show 0 < k from hk]

/-- A shortest continuation using two different random coordinates with
at most five gates has exactly one extra slot. Its low bit is always zero. -/
theorem extra (hk : 3 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (hmin : ∀ n < L.length, ¬ Can d n (Raw (k := k) (m := m)))
    (hl : L.length ≤ 5) (hi : r i ∈ S) (hj : r j ∈ S) (hne : i ≠ j) :
    ∃ e, S + U = six i j + {e} ∧ ∀ x y t, bit x y t e = false := by
  classical
  have hp : 1 ≤ k := by omega
  obtain ⟨ha,hb⟩ := shares hp h hr
  have hu : (a : V k m) ≠ b := fun e => one_ne_zero_bitVec hp (congrFun (congrFun (congrFun e 1) 0) 0)
  have hv (l : Fin m) : (a : V k m) ≠ r l :=
    fun e => one_ne_zero_bitVec hp (congrFun (congrFun (congrFun e 1) 0) 0)
  have hw (l : Fin m) : (b : V k m) ≠ r l :=
    fun e => one_ne_zero_bitVec hp (congrFun (congrFun (congrFun e 0) 1) 0)
  have hij : (r i : V k m) ≠ r j := by
    intro e
    apply one_ne_zero_bitVec hp
    simpa [r,hne.symm] using congrFun (congrFun (congrFun e 0) 0) (Function.update 0 i 1)
  have cap : six i j ≤ S + U := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases h₁ : z = a
    · subst z
      have := Multiset.count_pos.mpr ha
      simp [six,hu,hv]
      omega
    by_cases h₂ : z = b
    · subst z
      have := Multiset.count_pos.mpr hb
      simp [six,h₁,hw]
      omega
    by_cases h₃ : z = r i
    · subst z
      simpa [six,count_cons,h₁,h₂,hij] using
        Multiset.le_iff_count.mp (twice hp h hr hmin hi) (r i)
    by_cases h₄ : z = r j
    · subst z
      simpa [six,count_cons,h₁,h₂,h₃] using
        Multiset.le_iff_count.mp (twice hp h hr hmin hj) (r j)
    simp [six,h₁,h₂,h₃,h₄]
  obtain ⟨T,he⟩ := Multiset.le_iff_exists_add.mp cap
  have ht : card T = 1 := by
    have he' := congrArg card he
    simp only [six,card_add,card_cons,card_zero] at he'
    have := h.slots
    have := h.five hk hr
    omega
  have res (x y t) : mass (fun z => (bit x y t z).toNat) T % 2 = 0 := by
    have hp := parity h x y t
    rw [he] at hp
    simp only [six,mass,cons_add,zero_add,map_cons,sum_cons,bit,a,b,r] at hp ⊢
    generalize par x = u, par y = v at hp
    cases u <;> cases v <;> simp at hp <;> omega
  obtain ⟨e,he'⟩ := card_eq_one.mp ht
  subst T
  refine ⟨e,he,fun x y t => ?_⟩
  have hp := res x y t
  simp only [mass,map_singleton,sum_singleton] at hp
  cases h' : bit x y t e
  · rfl
  · rw [h'] at hp
    contradiction

/-- A shortest binary continuation with g gates reads at most g / 2
random coordinates. The two input shares consume the other two slots. -/
theorem Net.wordSlots (hk : 1 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (hmin : ∀ n < L.length, ¬ Can d n (Raw (k := k) (m := m)))
    (T : Finset (Fin m)) (ht : ∀ i ∈ T, r i ∈ S) : 2 * T.card ≤ L.length := by
  classical
  obtain ⟨ha,hb⟩ := shares hk h hr
  have hab : (a : V k m) ≠ b := fun e =>
    one_ne_zero_bitVec hk (congrFun (congrFun (congrFun e 1) 0) 0)
  have fa (l : Fin m) : (a : V k m) ≠ r l := fun e =>
    one_ne_zero_bitVec hk (congrFun (congrFun (congrFun e 1) 0) 0)
  have fb (l : Fin m) : (b : V k m) ≠ r l := fun e =>
    one_ne_zero_bitVec hk (congrFun (congrFun (congrFun e 0) 1) 0)
  have inj : Function.Injective (r (k := k) (m := m)) := by
    intro i j e
    by_contra hn
    apply one_ne_zero_bitVec hk
    simpa [r,Ne.symm hn] using congrFun (congrFun (congrFun e 0) 0) (Function.update 0 i 1)
  let D := T.val.map (r (k := k))
  have nd : D.Nodup := T.nodup.map inj
  have cap : a ::ₘ b ::ₘ (D + D) ≤ S + U := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hz : z ∈ D
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      have two := le_iff_count.mp (twice hk h hr hmin (ht i hi)) (r i)
      have one := nodup_iff_count_eq_one.mp nd _ hz
      simpa [count_cons,(fa i).symm,(fb i).symm,one] using two
    have no := count_eq_zero.mpr hz
    by_cases h₁ : z = a
    · subst z
      have := count_pos.mpr ha
      simp [no,hab]
      omega
    by_cases h₂ : z = b
    · subst z
      have := count_pos.mpr hb
      simp [no,hab.symm]
      omega
    simp [no,h₁,h₂]
  have le := card_le_card cap
  simp only [card_cons,card_add,D,card_map,Finset.card_val,h.slots] at le
  omega

private def thin {q : ℕ} (e : (Fin q → BitVec k) → Fin m → BitVec k) (z : V k m) :
    V k q := fun u v t => z u v (e t)

private theorem projectTape {q : ℕ} (h : Net d S U L)
    (e : (Fin q → BitVec k) → Fin m → BitVec k)
    (p : (Fin m → BitVec k) → Fin q → BitVec k)
    (he : ∀ z ∈ S, ∀ u v t, z u v (e (p t)) = z u v t) :
    Can d L.length (fun f => ∃ z ∈ S, thin e z = f) := by
  induction h with
  | done x y h =>
    refine ⟨_,_,_,.done (thin e x) (thin e y) (fun u v t => h u v (e t)),le_rfl,?_⟩
    simp only [forall_mem_cons]
    exact ⟨⟨_,by simp,rfl⟩,⟨_,by simp,rfl⟩,by simp⟩
  | dup _ ih =>
    exact (ih (fun z hz => he z (by simpa using hz))).mono le_rfl
      fun _ ⟨z,hz,hf⟩ => ⟨z,by simpa using hz,hf⟩
  | @step o x y S U L hs _ ih =>
    have hz (u v t) : val (o,x,y) u v (e (p t)) = val (o,x,y) u v t := by
      simp only [val,he x (by simp),he y (by simp)]
    apply Can.gate o (x := thin e x) (y := thin e y) ⟨x,by simp,rfl⟩ ⟨y,by simp,rfl⟩
    · change Good (thin e (val (o,x,y)))
      rcases hs with hs | hs
      · left
        intro u v t w
        obtain ⟨s,h⟩ := hs u v (e t) w
        exact ⟨p s,(hz u w s).trans h⟩
      · right
        intro v u t w
        obtain ⟨s,h⟩ := hs v u (e t) w
        exact ⟨p s,(hz w v s).trans h⟩
    apply (ih (forall_mem_cons.mpr ⟨hz,fun z h => he z (by simp [h])⟩)).mono le_rfl
    rintro _ ⟨z,hz',rfl⟩
    rcases mem_cons.mp hz' with rfl | hm
    · exact .inr rfl
    · exact .inl ⟨z,by simp [hm],rfl⟩

/-- Arbitrary tape lengths reduce to half the gate budget in the binary
support model. Unused coordinates can be set to zero. -/
theorem Can.compact {g : ℕ} (hk : 1 ≤ k) (h : Can d g (Raw (k := k) (m := m))) :
    Can d g (Raw (k := k) (m := g/2)) := by
  classical
  have ex : ∃ j, Can d j (Raw (k := k) (m := m)) := ⟨g,h⟩
  have hg := Nat.find_min' ex h
  obtain ⟨T,B,K,hn,hl,hr⟩ := Nat.find_spec ex
  let I := Finset.univ.filter fun i : Fin m => r i ∈ T
  have le := hn.wordSlots hk hr (fun j hj => Nat.find_min ex (hj.trans_le hl)) I
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (g/2)) by
      rw [Fintype.card_coe,Fintype.card_fin]
      omega)
  let e (s : Fin (g/2) → BitVec k) (i : Fin m) := if hi : i ∈ I then s (f ⟨i,hi⟩) else 0
  let p (t : Fin m → BitVec k) := Function.extend f (fun i => t i.val) 0
  have eq (i : Fin m) (hi : r i ∈ T) (t) : e (p t) i = t i := by
    have hm : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [show e (p t) i = p t (f ⟨i,hm⟩) from dite_eq_left hm]
    exact f.injective.extend_apply _ _ _
  have back : ∀ z ∈ T, ∀ u v t, z u v (e (p t)) = z u v t := by
    intro z hz u v t
    rcases hr z hz with rfl | rfl | ⟨i,rfl⟩
    · rfl
    · rfl
    · exact eq i hz t
  apply (projectTape hn e p back).mono (hl.trans hg)
  rintro _ ⟨z,hz,rfl⟩
  rcases hr z hz with rfl | rfl | ⟨i,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · have hm : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    exact .inr (.inr ⟨f ⟨i,hm⟩,funext fun _ => funext fun _ => funext fun _ => dite_eq_left hm⟩)

end Masking.PINILimits.Uses
