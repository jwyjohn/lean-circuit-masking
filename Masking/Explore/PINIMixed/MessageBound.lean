/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.FourMessage
public import Masking.Explore.PINILimits.Parity
import Masking.Security.Folklore.XorSum

/-!
# Width limit of the two-message exchange for B2A

The second message is the second share XOR the address mask. The first
message permutes a pad. Two addresses force distinct pairs of local
outputs. At width five their number exceeds the number of word pads.
The two views are L(x,p,y XOR r) and R(y,r,S(x,r,p)).
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table.Exchange
variable {k : ℕ} {P : Type}

private theorem cancelXor (a : BitVec k) : a ^^^ a = 0 := BitVec.xor_self

private theorem shift [Finite P] (S : BitVec k → BitVec k → P → P)
    (L : BitVec k → P → BitVec k → BitVec k) (R : BitVec k → BitVec k → P → BitVec k)
    (hs : ∀ x r, Function.Injective (S x r))
    (h : ∀ x y r p, L x p (y ^^^ r) + R y r (S x r p) = x ^^^ y)
    (p : P) (x : BitVec k) :
    ∃ q, ∀ b, L 0 q b = L 0 p b + (x ^^^ b) + (x ^^^ b) - b - b := by
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (hs x 0) (S 0 0 p)
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective (hs 0 x) (S x x a)
  refine ⟨q,fun b => ?_⟩
  have h₀ := h 0 b 0 p
  have h₁ := h x b 0 a
  have h₂ := h x (b ^^^ x) x a
  have h₃ := h 0 (b ^^^ x) x q
  rw [xor_zero_word,zero_xor_word] at h₀
  rw [xor_zero_word,ha] at h₁
  rw [BitVec.xor_assoc,cancelXor,xor_zero_word,BitVec.xor_comm b x,
    ← BitVec.xor_assoc,cancelXor,zero_xor_word] at h₂
  rw [BitVec.xor_assoc,cancelXor,xor_zero_word,hq,zero_xor_word,
    BitVec.xor_comm b x] at h₃
  rw [eq_sub_of_add_eq h₃,eq_sub_of_add_eq h₀,eq_sub_of_add_eq' h₂,
    eq_sub_of_add_eq h₁]
  abel

private def mul (k d i : ℕ) := BitVec.ofNat k (d*i)

private theorem reach (L : P → BitVec k → BitVec k) (p₀ : P)
    (h : ∀ p x, ∃ q, ∀ b, L q b = L p b + (x ^^^ b) + (x ^^^ b) - b - b)
    (i j : ℕ) :
    ∃ p, L p 0 = L p₀ 0 + mul k 2 i + mul k 4 j ∧
         L p 2 = L p₀ 2 + mul k 2 i - mul k 4 j := by
  have one : (1 : BitVec k) ^^^ 2 = 1+2 := by
    change BitVec.ofNat k 1 ^^^ BitVec.ofNat k 2 = _
    rw [← BitVec.ofNat_xor]
    exact BitVec.ofNat_add 1 2
  have a : ∃ p, L p 0 = L p₀ 0 + mul k 2 i ∧ L p 2 = L p₀ 2 + mul k 2 i := by
    induction i with
    | zero => exact ⟨p₀,by simp [mul],by simp [mul]⟩
    | succ i ih =>
      obtain ⟨p,hp,hp'⟩ := ih
      obtain ⟨q,hq⟩ := h p 1
      have e : mul k 2 (i+1) = mul k 2 i + (1+1) := by
        unfold mul
        rw [Nat.mul_succ,BitVec.ofNat_add]
        exact congrArg _ (BitVec.ofNat_add 1 1)
      refine ⟨q,?_,?_⟩
      · rw [hq,hp,e,xor_zero_word]; abel
      · rw [hq,hp',e,one]; abel
  induction j with
  | zero => simpa [mul] using a
  | succ j ih =>
    obtain ⟨p,hp,hp'⟩ := ih
    obtain ⟨q,hq⟩ := h p 2
    have e : mul k 4 (j+1) = mul k 4 j + (2+2) := by
      unfold mul
      rw [Nat.mul_succ,BitVec.ofNat_add]
      exact congrArg _ (BitVec.ofNat_add 2 2)
    refine ⟨q,?_,?_⟩
    · rw [hq,hp,e,xor_zero_word]; abel
    · rw [hq,hp',e,cancelXor]; abel

private theorem mul_inj {d n : ℕ} (hle : d*n ≤ 2^k) (hd : 0 < d)
    {a b : Fin n} (e : mul k d a = mul k d b) : a = b := by
  have h (i : Fin n) : d*i.val < 2^k := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left i.isLt hd) hle
  have he := congrArg BitVec.toNat e
  simp only [mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (h a),Nat.mod_eq_of_lt (h b)] at he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd he)

/-- For these exchange views at width at least three, two addresses
require at least 2^(2*k-4) pads. -/
theorem pad_lower {A : Type} [Fintype A] [Nonempty A] (hk : 3 ≤ k)
    (S : BitVec k → BitVec k → A → A)
    (L : BitVec k → A → BitVec k → BitVec k) (R : BitVec k → BitVec k → A → BitVec k)
    (hs : ∀ x r, Function.Injective (S x r))
    (h : ∀ x y r p, L x p (y ^^^ r) + R y r (S x r p) = x ^^^ y) :
    2^(k-1) * 2^(k-3) ≤ Fintype.card A := by
  obtain ⟨p₀⟩ := ‹Nonempty A›
  have e : 2*2^(k-1) = 2^k := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have bound : 8*2^(k-3) = 2^k := by
    rw [show 8 = 2^3 by decide, ← pow_add, Nat.add_sub_of_le hk]
  let I := Fin (2^(k-1)) × Fin (2^(k-3))
  choose f hf hf' using fun i : I => reach (L 0) p₀ (shift S L R hs h) i.1 i.2
  have him : Function.Injective f := by
    intro a b hab
    have x := (hf a).symm.trans ((congrArg (fun p => L 0 p 0) hab).trans (hf b))
    have y := (hf' a).symm.trans ((congrArg (fun p => L 0 p 2) hab).trans (hf' b))
    have u (i : I) : L 0 p₀ 0 + mul k 2 i.1 + mul k 4 i.2 -
        (L 0 p₀ 2 + mul k 2 i.1 - mul k 4 i.2) = L 0 p₀ 0 - L 0 p₀ 2 + mul k 8 i.2 := by
      have he : mul k 8 i.2 = mul k 4 i.2 + mul k 4 i.2 := by
        unfold mul
        rw [← BitVec.ofNat_add,← Nat.add_mul]
      rw [he]
      abel
    have z := u a
    rw [x,y,u b] at z
    have j : b.2 = a.2 := mul_inj bound.le (by decide) (add_left_cancel z)
    rw [j] at x
    exact Prod.ext (mul_inj e.le (by decide) (add_left_cancel (add_right_cancel x))) j.symm
  simpa only [I,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ him

/-- With an XOR address and one permuted pad, correct B2A forces at most four bits.
The local functions can be arbitrary functions of the indicated arguments. -/
theorem width_le_four (S L R : BitVec k → BitVec k → BitVec k → BitVec k)
    (hs : ∀ x r, Function.Injective (S x r))
    (h : ∀ x y r p, L x p (y ^^^ r) + R y r (S x r p) = x ^^^ y) :
    k ≤ 4 := by
  by_contra! hk
  have hc := pad_lower (by omega : 3 ≤ k) S L R hs h
  rw [PINILimits.card_word,← pow_add] at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < k-1 + (k-3) by omega)).not_ge hc

/-- No choice of expressions in this message format gives B2A from width five. -/
theorem not_implements_b2a (E : Exchange k) (hk : 5 ≤ k) :
    ¬ Implements (E.layout.circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro h
  apply Nat.not_le_of_gt (show 4 < k from hk)
  refine width_le_four (fun x r p => E.send.eval ![x,r,p]) (fun x p b => E.left.eval ![x,p,b])
    (fun y r a => E.right.eval ![y,r,a]) E.inj ?_
  intro x y r p
  have he := h (fun _ => ![x,y]) ![r,p] 0
  rw [E.layout.output] at he
  simp only [xorEncoding,addEncoding,Fin.sum_univ_two,xorSum_two] at he
  exact he

end Masking.PINIMixed.Pipeline.Table.Exchange
