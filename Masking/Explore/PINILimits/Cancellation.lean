/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ParityFlow

/-!
# Cancellation at the first wire of identically even value

Each share contributes one parity coefficient. Neither coefficient can
cancel. The first identically even wire therefore uses two equal nonzero
random coefficients. Counting those coefficients on wires without share
coefficients shows that both occurrences go to that cancellation.
-/

@[expose] public section

namespace Masking.PINILimits.Uses

open Multiset

variable {k m : ℕ} {d : Bool} {S U : Multiset (V k m)} {L : List (Gate k m)}
  {i j : Fin m} {e : V k m}

/-- Parity coefficient of the first share. -/
abbrev A : V k m → Bool := bit 1 0 0

/-- Parity coefficient of the second share. -/
abbrev B : V k m → Bool := bit 0 1 0

/-- Parity coefficient of a random coordinate. -/
def R (i : Fin m) : V k m → Bool := bit 0 0 (Function.update 0 i 1)

/-- Absence of the two share coefficients. -/
def Pure (z : V k m) := A z = false ∧ B z = false

/-- The two arguments of a gate cannot both carry the given coefficient. -/
def Apart (p : V k m → Bool) (l : Gate k m) :=
  ¬(p l.2.1 = true ∧ p l.2.2 = true)

private theorem small {α : Type} {l : List α} (f : α → ℕ)
    {x : α} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_add_right ..
    · exact (ih hx).trans (Nat.le_add_left ..)

private theorem pair {α : Type} {l : List α} (f : α → ℕ)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    f x + f y ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.add_le_add_left (small f ((List.mem_cons.mp hy).resolve_left hne.symm)) _
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Nat.add_comm (f x)]
      exact Nat.add_le_add_left (small f ((List.mem_cons.mp hx).resolve_left hne)) _
    exact (ih hx hy).trans (Nat.le_add_left ..)

private theorem apart (h : Net d S U L) (x y : BitVec k)
    (hm : mass (fun z => (bit x y 0 z).toNat) (S+U) = 1) :
    ∀ l ∈ L, Apart (bit x y 0) l := by
  have hb := h.budget (fun z => (bit x y 0 z).toNat) (by
    intro l _
    rw [gate_bit]
    cases bit x y 0 l.2.1 <;> cases bit x y 0 l.2.2 <;> decide)
  intro l hl he
  have hu := (small _ hl).trans (hb.trans hm.le)
  simp [loss,gate_bit,he.1,he.2] at hu

private theorem split {p : V k m → Bool} {l : Gate k m}
    (h : Apart p l) (hz : (p l.2.1 ^^ p l.2.2) = false) :
    p l.2.1 = false ∧ p l.2.2 = false := by
  unfold Apart at h
  cases hx : p l.2.1 <;> cases hy : p l.2.2 <;> simp_all

/-- A pure gate has two pure arguments when neither share can cancel. -/
theorem pure_args {l : Gate k m} (ha : Apart A l) (hb : Apart B l) (h : Pure (val l)) :
    Pure l.2.1 ∧ Pure l.2.2 := by
  obtain ⟨a,b⟩ := h
  rw [A,gate_bit] at a
  rw [B,gate_bit] at b
  exact ⟨⟨(split ha a).1,(split hb b).1⟩,⟨(split ha a).2,(split hb b).2⟩⟩

private def wt (i : Fin m) (z : V k m) :=
  if A z || B z then 0 else (R i z).toNat

private theorem wt_eq {z : V k m} (h : Pure z) (i : Fin m) : wt i z = (R i z).toNat := by
  simp only [wt,h.1,h.2,Bool.false_or,Bool.false_eq_true,ite_false]

private theorem bit_bound (i : Fin m) (l : Gate k m) :
    (R i (val l)).toNat ≤ (R i l.2.1).toNat + (R i l.2.2).toNat := by
  unfold R
  rw [gate_bit]
  generalize bit _ _ _ l.2.1 = u, bit _ _ _ l.2.2 = v
  cases u <;> cases v <;> decide

private theorem consumed (h : Net d S U L) (ha : ∀ l ∈ L, Apart A l)
    (hb : ∀ l ∈ L, Apart B l) (hi : mass (wt i) (S+U) = 2)
    (hr : ∀ z ∈ S, Raw z)
    (l : Gate k m) (hl : l ∈ L) (hp : Pure (val l)) (hz : R i (val l) = false)
    (hx : R i l.2.1 = true) : ∀ w ∈ L, R i (val w) = true → Pure (val w) := by
  have hu := h.budget (wt i) (by
    intro w hw
    by_cases he : Pure (val w)
    · obtain ⟨h₁,h₂⟩ := pure_args (ha w hw) (hb w hw) he
      rw [wt_eq he,wt_eq h₁,wt_eq h₂]
      exact bit_bound i w
    simp [Pure] at he
    simp [wt]
    split <;> simp_all)
  have hy : R i l.2.2 = true := by
    rw [R,gate_bit,show bit _ _ _ l.2.1 = true from hx] at hz
    simpa [R] using hz
  have he : loss (wt i) l = 2 := by
    obtain ⟨h₁,h₂⟩ := pure_args (ha l hl) (hb l hl) hp
    rw [loss,wt_eq h₁,wt_eq h₂,wt_eq hp,hx,hy,hz]
    rfl
  refine (h.all (fun z => R i z = true → Pure z) ?_ ?_).2
  · intro z hZ hz
    rcases hr z hZ with rfl | rfl | ⟨j,rfl⟩
    · exact absurd (show par (0 : BitVec k) = true from hz) (by rw [par_zero]; decide)
    · exact absurd (show par (0 : BitVec k) = true from hz) (by rw [par_zero]; decide)
    · exact ⟨par_zero,par_zero⟩
  · intro w hw _ h₁ h₂ hz'
    by_contra hn
    have hne : l ≠ w := by rintro rfl; exact hn hp
    have hh := (pair _ hl hw hne).trans (hu.trans hi.le)
    rw [he,loss] at hh
    have hw₀ : wt i (val w) = 0 := by simp [wt,Pure] at hn ⊢; grind
    have pos {z : V k m} (hP : R i z = true → Pure z) (he : R i z = true) : wt i z = 1 := by
      rw [wt_eq (hP he),he]; rfl
    have := bit_bound i w
    rw [hz'] at this
    cases e₁ : R i w.2.1
    · cases e₂ : R i w.2.2
      · simp [e₁,e₂] at this
      · have := pos h₂ e₂; omega
    · have := pos h₁ e₁; omega

private theorem active (hk : 1 ≤ k) {z : V k m} (hr : Raw z) :
    ¬ ∀ x y t, bit x y t z = false := by
  intro ht
  have ht' := ht 1 1 (fun _ => 1)
  rcases hr with rfl | rfl | ⟨l,rfl⟩ <;> exact Bool.noConfusion ((par_one hk).symm.trans ht')

private theorem wt_two (hk : 1 ≤ k) (hne : i ≠ j)
    (he : ∀ x y t, bit x y t e = false) :
    mass (wt i) (six i j + {e}) = 2 := by
  have ha : A e = false := he _ _ _
  have hb : B e = false := he _ _ _
  have hr : R i e = false := he _ _ _
  simp only [mass,six,cons_add,zero_add,map_cons,map_singleton,sum_cons,sum_singleton,wt,
    ha,hb,hr]
  simp only [A,B,R,bit,a,b,r,Pi.zero_apply,Function.update_self,Function.update_of_ne hne.symm,
    par_one hk,par_zero]
  rfl

/-- With two random words in seven slots, one random coefficient
cannot occur together with an input coefficient. -/
theorem cancel_pair (hk : 1 ≤ k) (h : Net d S U L) (hr : ∀ z ∈ S, Raw z)
    (hne : i ≠ j) (he : S + U = six i j + {e}) (hz : ∀ x y t, bit x y t e = false) :
    (∀ l ∈ L, Apart A l) ∧ (∀ l ∈ L, Apart B l) ∧
    ((∀ l ∈ L, R i (val l) = true → Pure (val l)) ∨
     (∀ l ∈ L, R j (val l) = true → Pure (val l))) := by
  have ha : ∀ l ∈ L, Apart A l := apart h 1 0 (by
    rw [he]
    simp only [mass,six,cons_add,zero_add,map_cons,map_singleton,sum_cons,sum_singleton,hz]
    simp only [bit,a,b,r,Pi.zero_apply,par_one hk,par_zero]
    rfl)
  have hb : ∀ l ∈ L, Apart B l := apart h 0 1 (by
    rw [he]
    simp only [mass,six,cons_add,zero_add,map_cons,map_singleton,sum_cons,sum_singleton,hz]
    simp only [bit,a,b,r,Pi.zero_apply,par_one hk,par_zero]
    rfl)
  have hS (z) (hs : z ∈ S) : z = a ∨ z = b ∨ z = r i ∨ z = r j := by
    have hm : z ∈ S + U := mem_add.mpr (.inl hs)
    rw [he] at hm
    simp only [six,mem_add,mem_cons,mem_singleton,notMem_zero,or_false] at hm
    have hne : z ≠ e := by rintro rfl; exact active hk (hr z hs) hz
    tauto
  refine ⟨ha,hb,?_⟩
  by_contra hn
  let P (z : V k m) := Pure z → R i z = true ∨ R j z = true
  have hu : ∀ z ∈ U, P z := (h.all P (by
    intro z hs hp
    rcases hS z hs with rfl | rfl | rfl | rfl
    · exact Bool.noConfusion ((par_one hk).symm.trans hp.1)
    · exact Bool.noConfusion ((par_one hk).symm.trans hp.2)
    · left; simp only [R,bit,r,Function.update_self,par_one hk]
    · right; simp only [R,bit,r,Function.update_self,par_one hk]) (by
    intro l hl _ hx _ hp
    by_contra hno
    rw [not_or] at hno
    have h₁ := (pure_args (ha l hl) (hb l hl) hp).1
    apply hn
    rcases hx h₁ with hri | hrj
    · left
      exact consumed h ha hb (by rw [he]; exact wt_two hk hne hz) hr l hl hp
        (Bool.eq_false_iff.mpr hno.1) hri
    · right
      have hs : six (k := k) i j = six j i := by
        simp only [six,← singleton_add]
        ac_rfl
      exact consumed h ha hb (by rw [he,hs]; exact wt_two hk hne.symm hz) hr l hl hp
        (Bool.eq_false_iff.mpr hno.2) hrj)).1
  have hmem : e ∈ S + U := by rw [he]; simp
  have heU := (mem_add.mp hmem).resolve_left (fun hs => active hk (hr e hs) hz)
  rcases hu e heU ⟨hz _ _ _,hz _ _ _⟩ with h | h <;>
    exact Bool.noConfusion (h.symm.trans (hz _ _ _))

end Masking.PINILimits.Uses
