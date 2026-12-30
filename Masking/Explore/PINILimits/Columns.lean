/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Joint

/-!
# Three shares with two additional majority columns

Consider a conversion that keeps a Boolean sharing of the majority
bits of input columns one and two. At each index combine the two
auxiliary bits with the conversion output. Assume that a change of
one input share preserves the joint support at the other two indices.
This condition concerns whole tuples at two indices.
-/

@[expose] public section

namespace Masking.PINILimits

open Joint

variable {k : ℕ} {R W : Type}

/-- The two majority bits of the input columns at positions one and two. -/
def columns (x : Fin 3 → BitVec k) : BitVec 2 :=
  let m := (x 0 &&& x 1) ^^^ (x 1 &&& x 2) ^^^ (x 2 &&& x 0)
  ((m.setWidth 3) >>> 1).setWidth 2

/-- Auxiliary Boolean shares of both columns admit joint support matching
with the conversion outputs at every pair of indices. -/
def WithColumns (G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec k) R W) : Prop :=
  ∃ z : (Fin 3 → BitVec k) → R → Fin 3 → BitVec 2, (∀ x r, xorSum (z x r) = columns x) ∧
    Matches (fun x r i => (G.output (fun _ => x) r 0 i, z x r i))

namespace Column

private def bits (a b : BitVec k) := (((a &&& b).setWidth 3) >>> 1).setWidth 2

private theorem aux (i : Fin 2) (a b : BitVec k) :
    diff (V := XorWord 2) columns i.succ 0 a b = bits a b := by
  change (columns (Pi.single i.succ a) ^^^ columns (0 : Fin 3 → BitVec k)) ^^^
    (columns (Pi.single (0 : Fin 3) b) ^^^ columns (pair i.succ 0 a b)) = bits a b
  fin_cases i <;> simp [pair,columns,bits,Fin.succ,BitVec.and_comm]

private theorem const_bits (hk : 3 ≤ k) (a b : ℕ) :
    bits (BitVec.ofNat k a) (BitVec.ofNat k b) = bits (BitVec.ofNat 3 a) (BitVec.ofNat 3 b) := by
  simp only [bits, ← BitVec.ofNat_and, BitVec.setWidth_ofNat_of_le hk, BitVec.setWidth_eq]

variable {U : Type} [AddCommGroup U] {f : R → Fin 2 → U × XorWord 2} {i : Fin 2}

private theorem combine {u v : U} {a b : BitVec 2}
    (h : Move f i (u,a)) (g : Move f i (v,b)) : Move f i (u+v,a ^^^ b) := h.add g

private theorem all_bits (h₁ : Move f i (0,(1 : BitVec 2))) (h₂ : Move f i (0,(2 : BitVec 2)))
    (t : BitVec 2) : Move f i (0,t) := by
  have cases : ∀ t : BitVec 2, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases cases t with rfl | rfl | rfl | rfl
  · exact fun r => ⟨r,by rw [show ((0,(0 : BitVec 2)) : U × XorWord 2) = 0 from rfl,
      Pi.single_zero, add_zero]⟩
  · exact h₁
  · exact h₂
  · have h := combine h₁ h₂
    rw [zero_add] at h
    exact h

private theorem adjust {u : U} {t : BitVec 2} (h : Move f i (u,t))
    (hb : ∀ a : BitVec 2, Move f i (0,a)) (b : BitVec 2) : Move f i (u,b) := by
  have hh := combine h (hb (t ^^^ b))
  rwa [add_zero, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hh

private theorem bound [Fintype R] [Nonempty R] (e : BitVec k → U) (he : Function.Injective e)
    (h : ∀ (i : Fin 2) (w : BitVec k) (b : BitVec 2), Move f i (e (w+w),b)) :
    (2 ^ (k-1) * 4) ^ 2 ≤ Fintype.card R := by
  let A := {v : BitVec k // par v = false}
  let embed (x : A × BitVec 2) : U × XorWord 2 := (e x.1.val,x.2)
  have hin : Function.Injective embed := fun _ _ eq =>
    Prod.ext (Subtype.ext (he (congrArg Prod.fst eq))) (Prod.mk.inj eq).2
  have hh (i : Fin 2) (x : A × BitVec 2) : Move f i (embed x) := by
    obtain ⟨w,hw⟩ := exists_double_of_par x.1.property
    unfold embed
    rw [hw]
    exact h i w x.2
  have hc := card_of_moves f embed hin hh
  rw [Fintype.card_prod,card_even,card_word,Fintype.card_fin] at hc
  exact hc

private def da (x : Fin 3 → BitVec k) : XorWord k × XorWord 2 :=
  (Finset.sum (M := BitVec k) Finset.univ x,columns x)
private def db (x : Fin 3 → BitVec k) : BitVec k × XorWord 2 := (xorSum x,columns x)

private theorem diff_a (i : Fin 2) (a b : BitVec k) :
    diff da i.succ 0 a b = (a ^^^ (b ^^^ (a+b)),bits a b) := by
  apply Prod.ext
  · change ((∑ l, (Pi.single i.succ a : Fin 3 → BitVec k) l) ^^^
      (∑ _l : Fin 3, (0 : BitVec k))) ^^^
      ((∑ l, (Pi.single (0 : Fin 3) b) l) ^^^ (∑ l, pair i.succ 0 a b l)) = a ^^^ (b ^^^ (a+b))
    simp [pair, Finset.sum_add_distrib]
  · exact aux i a b

private theorem diff_b (i : Fin 2) (a : BitVec k) :
    diff db i.succ 0 a a = (a+a,bits a a) := by
  apply Prod.ext
  · change (xorSum (Pi.single i.succ a) - xorSum (0 : Fin 3 → BitVec k)) +
      (xorSum (Pi.single (0 : Fin 3) a) - xorSum (pair i.succ 0 a a)) = a+a
    fin_cases i <;> simp [pair,Pi.single_apply,Fin.succ,xorSum_succ]
  · exact aux i a a

private theorem combineA {f : R → Fin 2 → XorWord k × XorWord 2}
    {u v : BitVec k} {a b : BitVec 2}
    (h : Move f i (u,a)) (g : Move f i (v,b)) : Move f i (u ^^^ v,a ^^^ b) := h.add g

private theorem shifts_a (hk : 3 ≤ k) {f : R → Fin 2 → XorWord k × XorWord 2}
    (h : ∀ a b : BitVec k, Move f i (a ^^^ (b ^^^ (a+b)),bits a b))
    (w : BitVec k) (b : BitVec 2) : Move f i (w+w,b) := by
  have c (a b : ℕ) := h (BitVec.ofNat k a) (BitVec.ofNat k b)
  have u := combineA (combineA (c 1 1) (c 1 3)) (c 2 2)
  have v := combineA (combineA (c 1 3) (c 1 7)) (c 4 4)
  simp only [const_bits hk,BitVec.ofNat_add_ofNat,← BitVec.ofNat_xor] at u v
  have hu : Move f i (0,(1 : BitVec 2)) := u
  have hv : Move f i (0,(2 : BitVec 2)) := v
  have ht := h w w
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at ht
  exact adjust ht (all_bits hu hv) b

private theorem shifts_b (hk : 3 ≤ k) {f : R → Fin 2 → BitVec k × XorWord 2}
    (h : ∀ a : BitVec k, Move f i (a+a,bits a a))
    (w : BitVec k) (b : BitVec 2) : Move f i (w+w,b) := by
  have c (a : ℕ) := h (BitVec.ofNat k a)
  have u := c 1
  have v := c 2
  have z := c 4
  simp only [const_bits hk] at u v z
  have step : Move f i (((1 : BitVec k)+1),(0 : BitVec 2)) := u
  have many (n : ℕ) : Move f i (BitVec.ofNat k n + BitVec.ofNat k n,(0 : BitVec 2)) := by
    induction n with
    | zero =>
      change Move f i ((0 : BitVec k)+0,(0 : BitVec 2))
      rw [zero_add]
      exact fun r => ⟨r,by rw [show ((0,(0 : BitVec 2)) : BitVec k × XorWord 2) = 0 from rfl,
        Pi.single_zero, add_zero]⟩
    | succ n ih =>
      rw [BitVec.ofNat_add, add_add_add_comm (BitVec.ofNat k n) (BitVec.ofNat k 1)]
      exact combine ih step
  have even (x : BitVec k) : Move f i (x+x,(0 : BitVec 2)) := by
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using many x.toNat
  have cancel (x : BitVec k) (t : BitVec 2) (hx : Move f i (x+x,t)) : Move f i (0,t) := by
    have he := combine hx (even (-x))
    rwa [show t ^^^ (0 : BitVec 2) = t from BitVec.xor_zero,
      show x + x + (-x + -x) = 0 by abel] at he
  have hu : Move f i (0,(1 : BitVec 2)) := cancel 2 _ v
  have hv : Move f i (0,(2 : BitVec 2)) := cancel 4 _ z
  exact adjust (even w) (all_bits hu hv) b

end Column

open Column

variable [Fintype R] [Nonempty R] {G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec k) R W}

/-- A2B with jointly protected majority columns needs two additional
random bits per observed index beyond the even-mask bound. -/
theorem card_of_columns_a2b (hk : 3 ≤ k) (h : WithColumns G)
    (hc : Implements G (addEncoding 3 (BitVec k)) (xorEncoding 3 k) fun s => s) :
    (2 ^ (k-1) * 4) ^ 2 ≤ Fintype.card R := by
  obtain ⟨z,hz,hm⟩ := h
  let Y (x : Fin 3 → BitVec k) (r : R) (i : Fin 3) : XorWord k × XorWord 2 :=
    (G.output (fun _ => x) r 0 i, z x r i)
  have he (x r) : ∑ i, Y x r i = da x := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact (xorSum_eq_sum _).symm.trans (hc (fun _ => x) r 0)
    · rw [Prod.snd_sum]
      exact (xorSum_eq_sum _).symm.trans (hz x r)
  apply bound (f := fun r (i : Fin 2) => Y 0 r i.succ) (fun x : BitVec k => x)
    (fun _ _ h => h)
  intro i w b
  apply shifts_a hk _ w b
  intro a b
  have hs := tail_move (Y := Y) hm he i a b
  rw [diff_a] at hs
  exact hs

/-- The same tape bound holds for a B2A retaining the two input majorities. -/
theorem card_of_columns_b2a (hk : 3 ≤ k) (h : WithColumns G)
    (hc : Implements G (xorEncoding 3 k) (addEncoding 3 (BitVec k)) fun s => s) :
    (2 ^ (k-1) * 4) ^ 2 ≤ Fintype.card R := by
  obtain ⟨z,hz,hm⟩ := h
  let Y (x : Fin 3 → BitVec k) (r : R) (i : Fin 3) : BitVec k × XorWord 2 :=
    (G.output (fun _ => x) r 0 i, z x r i)
  have he (x r) : ∑ i, Y x r i = db x := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact hc (fun _ => x) r 0
    · rw [Prod.snd_sum]
      exact (xorSum_eq_sum _).symm.trans (hz x r)
  apply bound (f := fun r (i : Fin 2) => Y 0 r i.succ) (fun x : BitVec k => x)
    (fun _ _ h => h)
  intro i w b
  apply shifts_b hk _ w b
  intro a
  have hs := tail_move (Y := Y) hm he i a a
  rw [diff_b] at hs
  exact hs

private theorem words_columns {m : ℕ} (hk : 3 ≤ k)
    (h : (2 ^ (k-1) * 4) ^ 2 ≤ Fintype.card (Fin m → BitVec k)) : 3 ≤ m := by
  rw [Fintype.card_fun,card_word,Fintype.card_fin,show 4 = 2^2 from rfl,
    ← pow_add,← pow_mul,← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  by_contra! hm
  have := Nat.mul_le_mul_left k (show m ≤ 2 by omega)
  omega

/-- Jointly retaining the two majority columns rules out two random words
for a three-share conversion in either direction. -/
theorem three_le_randCount_of_columns (hk : 3 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3)
    (h : WithColumns (c.toGadget (wordInterp k)))
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 3 (BitVec k)) (xorEncoding 3 k)
        (fun s => s) ∨
      Implements (c.toGadget (wordInterp k)) (xorEncoding 3 k) (addEncoding 3 (BitVec k))
        (fun s => s)) : 3 ≤ c.randCount := by
  apply words_columns hk
  exact hc.elim (card_of_columns_a2b hk h) (card_of_columns_b2a hk h)

end Masking.PINILimits
