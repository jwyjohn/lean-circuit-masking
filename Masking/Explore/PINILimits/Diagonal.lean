/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Cancellation
public import Masking.Explore.PINILimits.Six

/-!
# A common word on every random port

On the three low bits, an odd coefficient of the common tape makes
the wire a permutation of that tape. Under the seven-slot hypotheses of
`cancel_pair`, one tape coefficient occurs only at gates without
share coefficients. The cancellation conclusion uses those slot
hypotheses.
-/

@[expose] public section

namespace Masking.PINILimits.Uses

open Multiset

variable {k m n : ℕ} {d : Bool} {S U : Multiset (V k m)} {L : List (Gate k m)}
  {i j : Fin m} {e : V k m}

private abbrev W := BitVec 3

private def low (z : V k m) : Lanes.Fn :=
  fun s => (z (s.1.setWidth k) (s.2.1.setWidth k) (fun _ => s.2.2.setWidth k)).setWidth 3

private theorem low_gate (hk : 3 ≤ k) (l : Gate k m) :
    low (val l) = Lanes.op l.1 (low l.2.1) (low l.2.2) := by
  obtain ⟨o,x,y⟩ := l
  funext s
  fin_cases o
  · exact BitVec.setWidth_xor ..
  · exact BitVec.setWidth_add _ _ hk
  · exact ThreeBits.run_low hk 4 _ _

private abbrev D : V k m → Bool := bit 0 0 (fun _ => 1)

private def mask (i : Fin 3) : W := if i = 0 then 0 else if i = 1 then 1 else 3
private def eqBelow (i : Fin 3) (x y : W) := (x &&& mask i) == (y &&& mask i)
private def delta (i : Fin 3) (x y : W) := (x ^^^ y).getLsbD i

private abbrev Compatible (i o : Fin 3) :=
  ∀ x x' y y' : W, eqBelow i x x' → eqBelow i y y' →
    eqBelow i (op o x y) (op o x' y') ∧
      delta i (op o x y) (op o x' y') = (delta i x x' ^^ delta i y y')

private theorem compatible (i o : Fin 3) : Compatible i o := by
  fin_cases i <;> fin_cases o <;> decide +kernel

private def Tri (z : V k m) :=
  ∀ (i : Fin 3) (x y : W), eqBelow i x y → delta i x y = true →
    let f (t : W) := low z (1,0,t)
    eqBelow i (f x) (f y) ∧ delta i (f x) (f y) = D z

private theorem tri_raw (hk : 3 ≤ k) (z : V k m) (h : Raw z) : Tri z := by
  intro i x y he hd
  rcases h with rfl | rfl | ⟨j,rfl⟩
  · simp [low,a,D,bit,eqBelow,delta,par]
  · simp [low,b,D,bit,eqBelow,delta,par]
  · simp only [low,r,ThreeBits.lift_low hk,D,bit,par_one (by omega : 1 ≤ k)]
    exact ⟨he,hd⟩

private theorem tri_gate (hk : 3 ≤ k) (l : Gate k m)
    (h₁ : Tri l.2.1) (h₂ : Tri l.2.2) : Tri (val l) := by
  intro i x y he hd
  obtain ⟨hx,dx⟩ := h₁ i x y he hd
  obtain ⟨hy,dy⟩ := h₂ i x y he hd
  dsimp only
  rw [low_gate hk,D,gate_bit]
  have h := compatible i l.1 _ _ _ _ hx hy
  rw [dx,dy] at h
  obtain ⟨o,u,v⟩ := l
  fin_cases o <;> exact h

private theorem perm {z : V k m} (ht : Tri z) (hd : D z = true) : Lanes.Good (low z) := by
  let f := fun t => low z (1,0,t)
  have hin : Function.Injective f := by
    intro x y he
    by_contra hn
    have test : ∀ x y : W, x ≠ y → ∃ i, eqBelow i x y ∧ delta i x y = true := by decide
    obtain ⟨i,hi,hx⟩ := test x y hn
    have hy : delta i (f x) (f y) = D z := (ht i x y hi hx).2
    rw [he,hd] at hy
    simp [delta] at hy
  obtain ⟨u,hu⟩ := (Finite.surjective_of_injective hin) 0
  exact ⟨u,.inl hu⟩

private theorem witness (hk : 3 ≤ k) {z : V k m}
    (t : W) (h : (z 1 0 (fun _ => t.setWidth k)).setWidth 3 = 0 ∨
      (z 0 1 (fun _ => t.setWidth k)).setWidth 3 = 0) : Lanes.Good (low z) := by
  refine ⟨t,?_⟩
  have one : (1 : W).setWidth k = 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show 1 < 2^k from Nat.one_lt_two_pow (by omega))]
  simpa only [low,one,show (0 : W).setWidth k = 0 by simp] using h

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide +revert

private theorem basis (hk : 3 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (he : S + U = six i j + {e}) (hz : ∀ x y t, bit x y t e = false)
    (hne : i ≠ j) :
    ∀ l ∈ L, Lanes.Good (low (val l)) := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨ha,hb,hc⟩ := cancel_pair hk' h hr hne he hz
  let P (z : V k m) :=
    z 0 0 0 = 0 ∧ Tri z ∧
    (A z = false → z 1 0 0 = 0) ∧ (B z = false → z 0 1 0 = 0) ∧
    D z = (R i z ^^ R j z) ∧
    ∀ x y t, bit x y t z =
      (((A z && par x) ^^ (B z && par y)) ^^ ((R i z && par (t i)) ^^ (R j z && par (t j))))
  have raw (z) (hs : z ∈ S) : P z := by
    have hm : z ∈ S + U := mem_add.mpr (.inl hs)
    rw [he] at hm
    simp only [six,mem_add,mem_cons,mem_singleton,notMem_zero,or_false] at hm
    have hne' : z ≠ e := by
      intro eq
      have hh := hz 1 1 (fun _ => 1)
      rw [← eq] at hh
      rcases hr z hs with rfl | rfl | ⟨_,rfl⟩ <;> exact Bool.noConfusion ((par_one hk').symm.trans hh)
    have H := tri_raw hk z (hr z hs)
    rcases show z = a ∨ z = b ∨ z = r i ∨ z = r j by tauto with rfl | rfl | rfl | rfl <;>
      simp only [P,H,A,B,D,R,bit,a,b,r,Pi.zero_apply,par_one hk',par_zero,
        Function.update_self,Function.update_of_ne hne,Function.update_of_ne hne.symm] <;> simp
  have step (l) (hl : l ∈ L) (_ : Good (val l)) (h₁ : P l.2.1) (h₂ : P l.2.2) : P (val l) := by
    obtain ⟨z₁,t₁,a₁,b₁,d₁,p₁⟩ := h₁
    obtain ⟨z₂,t₂,a₂,b₂,d₂,p₂⟩ := h₂
    have zero {x y t} (hx : l.2.1 x y t = 0) (hy : l.2.2 x y t = 0) :
        val l x y t = 0 := by
      rw [val,hx,hy]
      generalize l.1 = o
      fin_cases o <;> simp [op]
    refine ⟨zero z₁ z₂,tri_gate hk l t₁ t₂,?_,?_,?_,?_⟩
    · intro h
      rw [A,gate_bit] at h
      have ht := ha l hl
      have hq : A l.2.1 = false ∧ A l.2.2 = false := by
        change (A l.2.1 ^^ A l.2.2) = false at h
        unfold Apart at ht
        cases hx : A l.2.1 <;> cases hy : A l.2.2 <;> simp [hx,hy] at h ht ⊢
      exact zero (a₁ hq.1) (a₂ hq.2)
    · intro h
      rw [B,gate_bit] at h
      have ht := hb l hl
      have hq : B l.2.1 = false ∧ B l.2.2 = false := by
        change (B l.2.1 ^^ B l.2.2) = false at h
        unfold Apart at ht
        cases hx : B l.2.1 <;> cases hy : B l.2.2 <;> simp [hx,hy] at h ht ⊢
      exact zero (b₁ hq.1) (b₂ hq.2)
    · simp only [D,R] at d₁ d₂ ⊢
      rw [gate_bit,gate_bit,gate_bit,d₁,d₂]
      exact shuffle _ _ _ _
    · intro x y t
      rw [gate_bit,p₁,p₂]
      simp only [A,B,R,gate_bit,Bool.and_xor_distrib_right]
      rw [shuffle, shuffle (_ && _) (_ && _) (_ && _) (_ && _),
        shuffle (_ && par (t i)) (_ && _) (_ && _) (_ && _)]
  intro l hl
  obtain ⟨z,t,za,zb,dd,p⟩ := (h.all P raw step).2 l hl
  have safe := (h.all Good (by
    intro x hx
    rcases hr x hx with rfl | rfl | ⟨_,rfl⟩
    · exact .inl fun _ _ t _ => ⟨t,rfl⟩
    · exact .inr fun _ _ t _ => ⟨t,rfl⟩
    · exact .inl fun _ _ t _ => ⟨t,rfl⟩) (fun _ _ hs _ _ => hs)).2 l hl
  cases aa : A (val l) with
  | false => exact witness hk 0 (.inl (by
      rw [show (fun _ : Fin m => (0 : W).setWidth k) = 0 by funext; simp,za aa]; simp))
  | true =>
    cases bb : B (val l) with
    | false => exact witness hk 0 (.inr (by
        rw [show (fun _ : Fin m => (0 : W).setWidth k) = 0 by funext; simp,zb bb]; simp))
    | true =>
      apply perm t
      by_contra hn
      have hh : R i (val l) = false ∧ R j (val l) = false := by
        have hnp : ¬ Pure (val l) := fun hp => Bool.noConfusion (aa.symm.trans hp.1)
        have he : R i (val l) ≠ true ∨ R j (val l) ≠ true :=
          hc.imp (fun h hi => hnp (h l hl hi)) (fun h hj => hnp (h l hl hj))
        rw [dd] at hn
        cases hi : R i (val l) <;> cases hj : R j (val l) <;> simp [hi,hj] at hn he ⊢
      obtain ⟨u,hu | hu⟩ := safe.move z
      · have hp := p 1 0 u
        rw [aa,bb,hh.1,hh.2,bit,hu,par_zero,par_one hk'] at hp
        simp at hp
      · have hp := p 0 1 u
        rw [aa,bb,hh.1,hh.2,bit,hu,par_zero,par_one hk'] at hp
        simp at hp

private theorem single (hk : 3 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (hn : ¬ ∃ i j, r i ∈ S ∧ r j ∈ S ∧ i ≠ j) :
    ∀ l ∈ L, Lanes.Good (low (val l)) := by
  classical
  let w (t : Fin m → BitVec k) := if h : ∃ i, r i ∈ S then t h.choose else 0
  let P (z : V k m) := z 0 0 0 = 0 ∧ Good z ∧
    ∀ x y t, (z x y t).setWidth 3 = low z (x.setWidth 3,y.setWidth 3,(w t).setWidth 3)
  have p := (h.all P (by
    intro z hz
    rcases hr z hz with rfl | rfl | ⟨i,rfl⟩
    · exact ⟨rfl,.inl (fun _ _ t _ => ⟨t,rfl⟩),fun x y t => (ThreeBits.lift_low hk _).symm⟩
    · exact ⟨rfl,.inr (fun _ _ t _ => ⟨t,rfl⟩),fun x y t => (ThreeBits.lift_low hk _).symm⟩
    · refine ⟨rfl,.inl (fun _ _ t _ => ⟨t,rfl⟩),fun x y t => ?_⟩
      have he : ∃ j, r j ∈ S := ⟨i,hz⟩
      have hw : w t = t i := by
        unfold w
        rw [dite_eq_left he,show he.choose = i from Classical.byContradiction fun h =>
          hn ⟨_,_,he.choose_spec,hz,h⟩]
      simp only [low,r,hw,ThreeBits.lift_low hk]) (by
    rintro ⟨o,f,g⟩ _ hs ⟨hf,_,ef⟩ ⟨hg,_,eg⟩
    dsimp only at hf hg ef eg
    refine ⟨?_,hs,fun x y t => ?_⟩
    · change op o (f 0 0 0) (g 0 0 0) = 0
      rw [hf,hg]
      fin_cases o <;> simp [op]
    · rw [low_gate hk]
      have eq : (op o (f x y t) (g x y t)).setWidth 3 =
          op o ((f x y t).setWidth 3) ((g x y t).setWidth 3) := by
        fin_cases o
        · exact BitVec.setWidth_xor ..
        · exact BitVec.setWidth_add _ _ hk
        · exact ThreeBits.run_low hk 4 _ _
      rw [ef,eg] at eq
      fin_cases o <;> exact eq)).2
  intro l hl
  obtain ⟨hz,hs,he⟩ := p l hl
  obtain ⟨t,ht⟩ := hs.move hz
  have a : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  have b : (0 : BitVec k).setWidth 3 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  refine ⟨(w t).setWidth 3,?_⟩
  rcases ht with ht | ht
  · left
    simpa only [ht,a,b] using (he 1 0 t).symm
  · right
    simpa only [ht,a,b] using (he 0 1 t).symm

private theorem project (hk : 3 ≤ k) (h : Net d S U L)
    (hg : ∀ l ∈ L, Lanes.Good (low (val l))) (p : List Lanes.Fn)
    (hp : ∀ z ∈ S, low z ∈ p ∧ Lanes.Good (low z)) :
    ∃ q f g, Lanes.Path L.length p q ∧ f ∈ q ∧ g ∈ q ∧
      Lanes.Good f ∧ Lanes.Good g ∧ Lanes.Pair d f g := by
  induction h generalizing p with
  | done f g h =>
    obtain ⟨hf,sf⟩ := hp f (by simp)
    obtain ⟨hg,sg⟩ := hp g (by simp)
    refine ⟨p,_,_,.nil _,hf,hg,sf,sg,?_⟩
    rintro ⟨x,y,t⟩
    have e := congrArg (BitVec.setWidth 3) (h (x.setWidth k) (y.setWidth k) (fun _ => t.setWidth k))
    rw [ThreeBits.join_low hk,ThreeBits.join_low hk,ThreeBits.lift_low hk,
      ThreeBits.lift_low hk] at e
    exact e
  | dup _ ih => exact ih hg p (fun z hz => hp z (by simpa using hz))
  | @step o x y S U L _ _ ih =>
    obtain ⟨hx,sx⟩ := hp x (by simp)
    obtain ⟨hy,sy⟩ := hp y (by simp)
    have hz := hg _ List.mem_cons_self
    obtain ⟨q,f,g,ht,hq⟩ := ih (fun l hl => hg _ (List.mem_cons_of_mem _ hl))
      (low (val (o,x,y)) :: p) (by
        intro z he
        rcases mem_cons.mp he with rfl | he
        · exact ⟨List.mem_cons_self,hz⟩
        obtain ⟨h₁,h₂⟩ := hp z (by simp [he])
        exact ⟨List.mem_cons_of_mem _ h₁,h₂⟩)
    exact ⟨q,f,g,.cons ⟨hz,o,_,_,hx,hy,sx,sy,low_gate hk _⟩ ht,hq⟩

/-- The three-bit exclusion holds with any number of random ports. -/
theorem six_le (hk : 3 ≤ k) (h : Can d m (Raw (k := k) (m := n))) : 6 ≤ m := by
  obtain ⟨S,U,L,h,hl,hr⟩ := h
  by_contra hn
  have hmin : ∀ v < L.length, ¬ Can d v (Raw (k := k) (m := n)) := by
    rintro v hv ⟨T,W,K,ht,hk',hs⟩
    have := ht.five hk hs
    omega
  have he : L.length = 5 := by have := h.five hk hr; omega
  have hg : ∀ l ∈ L, Lanes.Good (low (val l)) := by
    by_cases hp : ∃ i j, r i ∈ S ∧ r j ∈ S ∧ i ≠ j
    · obtain ⟨i,j,hi,hj,hij⟩ := hp
      obtain ⟨e,he,hz⟩ := extra hk h hr hmin he.le hi hj hij
      exact basis hk h hr he hz hij
    exact single hk h hr hp
  obtain ⟨q,f,g,hp,hf,hg,sf,sg,hc⟩ := project hk h hg Lanes.sources (by
    intro z hz
    rcases hr z hz with rfl | rfl | ⟨i,rfl⟩
    · rw [show low (a : V k n) = fun s => s.1 from funext fun s => ThreeBits.lift_low hk _]
      exact ⟨by simp [Lanes.sources],0,.inr rfl⟩
    · rw [show low (b : V k n) = fun s => s.2.1 from funext fun s => ThreeBits.lift_low hk _]
      exact ⟨by simp [Lanes.sources],0,.inl rfl⟩
    · rw [show low (r i : V k n) = fun s => s.2.2 from funext fun s => ThreeBits.lift_low hk _]
      exact ⟨by simp [Lanes.sources],0,.inl rfl⟩)
  rw [he] at hp
  exact Lanes.no_five d hp hf hg sf sg hc

/-- The ports and two masks in the projected one-word model. -/
def Masked (z : V 3 1) :=
  Raw z ∨ z = val (0,a,r 0) ∨ z = val (0,b,r 0)

/-- Every decoding continuation from the projected mask pool that
satisfies Good at every gate needs at least five gates. -/
theorem five_of_masks (h : Can d m Masked) : 5 ≤ m := by
  obtain ⟨S,U,L,h,hl,hr⟩ := h
  have src : ∀ z ∈ S, low z ∈ Lanes.masks ∧ Lanes.Good (low z) ∧ z 0 0 0 = 0 := by
    intro z hz
    have e (z : V 3 1) : low z = fun s => z s.1 s.2.1 (fun _ => s.2.2) := by
      funext s
      simp only [low,BitVec.setWidth_eq]
    rw [e]
    rcases hr z hz with (rfl | rfl | ⟨i,rfl⟩) | rfl | rfl
    · exact ⟨by simp [Lanes.masks,Lanes.sources,a],⟨0,.inr rfl⟩,rfl⟩
    · exact ⟨by simp [Lanes.masks,Lanes.sources,b],⟨0,.inl rfl⟩,rfl⟩
    · exact ⟨by simp [Lanes.masks,Lanes.sources,r],⟨0,.inl rfl⟩,rfl⟩
    · exact ⟨by simp [Lanes.masks,val,op,a,r],⟨0,.inr rfl⟩,rfl⟩
    · exact ⟨by simp [Lanes.masks,val,op,b,r],⟨0,.inl rfl⟩,rfl⟩
  have hg : ∀ l ∈ L, Lanes.Good (low (val l)) := by
    have p := (h.all (fun z => z 0 0 0 = 0 ∧ Lanes.Good (low z))
      (fun z hz => ⟨(src z hz).2.2,(src z hz).2.1⟩) (by
        rintro ⟨o,x,y⟩ _ hs ⟨hx,_⟩ ⟨hy,_⟩
        dsimp only at hx hy
        have hz : val (o,x,y) 0 0 0 = 0 := by
          simp only [val,hx,hy]
          fin_cases o <;> rfl
        obtain ⟨t,ht⟩ := hs.move hz
        have et : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim _ i)
        refine ⟨hz,t 0,?_⟩
        simp only [low,BitVec.setWidth_eq,et]
        exact ht)).2
    exact fun l hl => (p l hl).2
  obtain ⟨q,f,g,hp,hf,hg,sf,sg,hc⟩ := project le_rfl h hg Lanes.masks
    (fun z hz => ⟨(src z hz).1,(src z hz).2.1⟩)
  by_contra hn
  have pad : ∀ t, L.length ≤ t → ∃ s, Lanes.Path t Lanes.masks s ∧ q ⊆ s := by
    intro t ht
    induction ht with
    | refl => exact ⟨q,hp,fun _ hx => hx⟩
    | step _ ih =>
      obtain ⟨s,hs,hi⟩ := ih
      have nxt : Lanes.Next s (Lanes.op 0 f f) :=
        ⟨⟨0,.inl BitVec.xor_self⟩,0,f,f,hi hf,hi hf,sf,sf,rfl⟩
      exact ⟨_,hs.push nxt,fun _ hx => List.mem_cons_of_mem _ (hi hx)⟩
  obtain ⟨s,hs,hi⟩ := pad (2+2) (by omega)
  exact Lanes.exclude (by rw [Lanes.masks_map]; exact Lanes.masks_checked d)
    hs (hi hf) (hi hg) sf sg hc

end Masking.PINILimits.Uses
