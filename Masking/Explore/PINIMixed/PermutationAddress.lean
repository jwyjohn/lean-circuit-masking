/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarrySave
public import Masking.Explore.PINIMixed.MessageBound

/-!
# Two addresses under arbitrary permutations

Fix a value of the address coins and use the addresses of zero and two.
Changing the coins generates translations of the pair of decoder values.
Only support conditions are needed. The other message can use a pad
of arbitrary type and need not permute it.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Permuted
variable {k : ℕ} {P R M : Type}

/-- Two local decoders and two messages with input-independent supports. -/
structure Format (k : ℕ) (P R M : Type) where
  /-- The masked address, a permutation for each address key. -/
  B : R → Equiv.Perm (BitVec k)
  /-- The return message. -/
  A : BitVec k → R → P → M
  /-- The first decoder has the pad and address. -/
  left : BitVec k → P → BitVec k → BitVec k
  /-- The second decoder has the key and return message. -/
  right : BitVec k → R → M → BitVec k
  /-- Each address can come from each input. -/
  address : ∀ b y, ∃ r, (B r).symm b = y
  /-- For a fixed key the support of the return message does not depend on x. -/
  support : ∀ x y r p, ∃ q, A x r p = A y r q
  /-- The arithmetic shares sum to the Boolean value on every tape. -/
  correct : ∀ x y r p, left x p (B r y) + right y r (A x r p) = x ^^^ y

namespace Format
variable (F : Format k P R M) (s : R)

/-- A possible simultaneous translation of the two values at input zero. -/
def Moves (a b : BitVec k) : Prop :=
  ∀ p, ∃ q, F.left 0 q (F.B s 0) = F.left 0 p (F.B s 0) + a ∧
    F.left 0 q (F.B s 2) = F.left 0 p (F.B s 2) + b

private theorem add {a b c d : BitVec k} (h : F.Moves s a b) (g : F.Moves s c d) :
    F.Moves s (a+c) (b+d) := by
  intro p
  obtain ⟨q,hq,hq'⟩ := h p
  obtain ⟨u,hu,hu'⟩ := g q
  exact ⟨u,by rw [hu,hq,add_assoc],by rw [hu',hq',add_assoc]⟩

private def carry (x y : BitVec k) := (x &&& y) + (x &&& y)

private theorem delta (x y : BitVec k) :
    (x ^^^ y) + carry x y = x+y := by
  simpa [CSA.reduce,carry,RandomFreeB2A.shiftLeft_one_eq_add] using CSA.reduce_sum ![x,y,0]

private theorem difference (x : BitVec k) (r : R) (p q : P)
    (h : F.A 0 r p = F.A x r q) (b : BitVec k) :
    F.left x q b = F.left 0 p b + x - carry x ((F.B r).symm b) := by
  let y := (F.B r).symm b
  have a := F.correct 0 y r p
  have z := F.correct x y r q
  rw [h,show 0 ^^^ y = y by simp,show F.B r y = b by simp [y]] at a
  rw [show F.B r y = b by simp [y]] at z
  rw [eq_sub_of_add_eq z,eq_sub_of_add_eq a,eq_sub_of_add_eq (delta x y)]
  abel

private theorem move (x : BitVec k) (r t : R) :
    F.Moves s (carry x ((F.B t).symm (F.B s 0)) - carry x ((F.B r).symm (F.B s 0)))
      (carry x ((F.B t).symm (F.B s 2)) - carry x ((F.B r).symm (F.B s 2))) := by
  intro p
  obtain ⟨u,hu⟩ := F.support 0 x r p
  obtain ⟨q,hq⟩ := F.support x 0 t u
  have e (b : BitVec k) := (F.difference x t q u hq.symm b).symm.trans
    (F.difference x r p u hu b)
  have atB (b : BitVec k) : F.left 0 q b =
      F.left 0 p b + (carry x ((F.B t).symm b) - carry x ((F.B r).symm b)) := by
    have hb := e b
    apply add_right_cancel (b := x)
    rw [eq_add_of_sub_eq hb]
    abel
  exact ⟨q,atB _,atB _⟩

private theorem bit (i : ℕ) (y : BitVec k) :
    carry (BitVec.twoPow k i) y = 0 ∨
    carry (BitVec.twoPow k i) y = BitVec.twoPow k i + BitVec.twoPow k i := by
  rw [carry,BitVec.and_comm,BitVec.and_twoPow]
  split <;> simp

private theorem one (y : BitVec k) : carry 1 y = 0 ∨ carry 1 y = 2 := by
  have h := bit 0 y
  rw [show BitVec.twoPow k 0 = (1 : BitVec k) from BitVec.twoPow_zero,
    show (1 : BitVec k) + 1 = 2 from (BitVec.ofNat_add 1 1).symm] at h
  exact h

private theorem two (y : BitVec k) : carry 2 y = 0 ∨ carry 2 y = 4 := by
  have h := bit 1 y
  have e : BitVec.twoPow k 1 = (2 : BitVec k) := by
    rw [BitVec.twoPow_eq,RandomFreeB2A.shiftLeft_one_eq_add]
    exact (BitVec.ofNat_add 1 1).symm
  rw [e] at h
  simpa only [show (2 : BitVec k) + 2 = 4 from (BitVec.ofNat_add 2 2).symm] using h

private theorem base :
    carry (1 : BitVec k) 1 = 2 ∧ carry (1 : BitVec k) 2 = 0 ∧ carry (2 : BitVec k) 2 = 4 := by
  have d : (1 : BitVec k) &&& 2 = 0 := by
    change 1#k &&& 2#k = 0#k
    rw [← BitVec.ofNat_and]
    rfl
  simp only [carry,d,BitVec.and_self,add_zero]
  exact ⟨(BitVec.ofNat_add 1 1).symm,trivial,(BitVec.ofNat_add 2 2).symm⟩

/-- The first bit translates both address values by two. -/
theorem diagonal : F.Moves s 2 2 := by
  obtain ⟨a,ha⟩ := F.address (F.B s 0) 1
  obtain ⟨b,hb⟩ := F.address (F.B s 2) 1
  have u := F.move s 1 s a
  have v := F.move s 1 s b
  have hz : carry (1 : BitVec k) 0 = 0 := by simp [carry]
  simp only [Equiv.symm_apply_apply,ha,hb,base.1,base.2.1,hz,sub_zero] at u v
  rcases one ((F.B a).symm (F.B s 2)) with e | e
  · rw [e] at u
    rcases one ((F.B b).symm (F.B s 0)) with f | f
    · rw [f] at v
      simpa only [add_zero,zero_add] using F.add s u v
    · rwa [f] at v
  · rwa [e] at u

/-- The second bit gives a translation at the second address only. -/
theorem vertical : F.Moves s 0 8 := by
  obtain ⟨a,ha⟩ := F.address (F.B s 0) 2
  have u := F.move s 2 a s
  have hz : carry (2 : BitVec k) 0 = 0 := by simp [carry]
  simp only [Equiv.symm_apply_apply,ha,base.2.2,hz,zero_sub] at u
  have v := F.add s (F.diagonal s) (F.diagonal s)
  have four : (2 : BitVec k) + 2 = 4 := (BitVec.ofNat_add 2 2).symm
  have eight : (4 : BitVec k) + 4 = 8 := (BitVec.ofNat_add 4 4).symm
  rw [four] at v
  rcases two ((F.B a).symm (F.B s 2)) with e | e
  · rw [e,sub_zero] at u
    simpa only [add_neg_cancel,eight] using F.add s v u
  · rw [e,sub_self] at u
    have w : F.Moves s 0 4 := by simpa only [add_neg_cancel,add_zero] using F.add s v u
    simpa only [add_zero,eight] using F.add s w w

private theorem steps {a b : ℕ}
    (h : F.Moves s (BitVec.ofNat k a) (BitVec.ofNat k b)) (i : ℕ) :
    F.Moves s (BitVec.ofNat k (a*i)) (BitVec.ofNat k (b*i)) := by
  induction i with
  | zero => exact fun p => ⟨p,by simp,by simp⟩
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,BitVec.ofNat_add,BitVec.ofNat_add]
    exact F.add s ih h

private theorem inject {d n : ℕ} (hd : 0 < d) (h : d*n ≤ 2^k) {a b : Fin n}
    (e : BitVec.ofNat k (d*a.val) = BitVec.ofNat k (d*b.val)) : a = b := by
  have bound (i : Fin n) : d*i.val < 2^k := (Nat.mul_lt_mul_of_pos_left i.isLt hd).trans_le h
  have he := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound a),Nat.mod_eq_of_lt (bound b)] at he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd he)

include F s in
/-- The return message alphabet needs at least 2k minus four bits.
The pad type has no size restriction. -/
theorem card [Nonempty P] [Fintype M] (hk : 3 ≤ k) :
    2^(k-1)*2^(k-3) ≤ Fintype.card M := by
  obtain ⟨p⟩ := ‹Nonempty P›
  let I := Fin (2^(k-1)) × Fin (2^(k-3))
  have reach (i : I) : ∃ q,
      F.left 0 q (F.B s 0) = F.left 0 p (F.B s 0) + BitVec.ofNat k (2*i.1.val) ∧
      F.left 0 q (F.B s 2) = F.left 0 p (F.B s 2) +
        (BitVec.ofNat k (2*i.1.val) + BitVec.ofNat k (8*i.2.val)) := by
    have a := F.steps s (a := 2) (b := 2) (F.diagonal s) i.1.val
    have b := F.steps s (a := 0) (b := 8) (F.vertical s) i.2.val
    simpa using F.add s a b p
  choose pad h0 h2 using reach
  have inj : Function.Injective (fun i => F.A 0 s (pad i)) := by
    intro i j e
    have matchAt (y : BitVec k) : F.left 0 (pad i) (F.B s y) = F.left 0 (pad j) (F.B s y) := by
      have h := F.correct 0 y s (pad i)
      rw [show F.A 0 s (pad i) = F.A 0 s (pad j) from e] at h
      exact add_right_cancel (h.trans (F.correct 0 y s (pad j)).symm)
    have a := matchAt 0
    have b := matchAt 2
    rw [h0,h0] at a
    have same := add_left_cancel a
    rw [h2,h2,same] at b
    refine Prod.ext (inject (by decide) ?_ same)
      (inject (by decide) ?_ (add_left_cancel (add_left_cancel b)))
    · rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    · rw [show 8 = 2^3 by decide,← pow_add,Nat.add_sub_of_le hk]
  simpa only [I,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- With one word for the return message these views require k at most four. -/
theorem width_le_four [Nonempty P] [Nonempty R] (G : Format k P R (BitVec k)) : k ≤ 4 := by
  obtain ⟨r⟩ := ‹Nonempty R›
  by_contra! hk
  have h := G.card r (by omega)
  rw [PINILimits.card_word,← pow_add] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < k-1+(k-3) by omega)).not_ge h

end Format
end Masking.PINIMixed.Pipeline.Permuted
