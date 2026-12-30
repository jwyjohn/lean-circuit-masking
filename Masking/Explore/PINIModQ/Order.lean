/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Parity

/-!
# A tape bound from the NI order

Expand a product of signs across the shares of a single bit.
The small subsets cancel by privacy. Each larger subset contributes a
multiple of the next power of two. An odd divisor of the modulus gives
two input laws of odd size.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ

variable {n k t q : ℕ} {R W : Type*}

private def term (i : ℕ) (x : BitVec k) : ℤ :=
  2 * (if x.getLsbD i then -1 else 0)

private theorem signs (i : ℕ) (x : Words n k) :
    ∏ j, (1 + term i (x j)) = if (xorSum x).getLsbD i then -1 else 1 := by
  induction n with
  | zero => simp [xorSum_zero]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih, xorSum_succ, BitVec.getLsbD_xor]
    unfold term
    cases (x 0).getLsbD i <;> cases (xorSum fun j => x j.succ).getLsbD i <;> decide

private theorem large [Fintype R] (i : ℕ) (f : R → Words n k)
    (S : Finset (Fin n)) (hS : t < S.card) :
    (2 : ℤ)^(t+1) ∣ ∑ a, ∏ j ∈ S, term i (f a j) := by
  refine Finset.dvd_sum fun a _ => ?_
  unfold term
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hS) _

/-- Two laws with equal marginals up to order t and opposite XOR bits
require a sample size divisible by two to the power t. -/
theorem two_pow_dvd_of_marginals [Fintype R] (i : ℕ) (f g : R → Words n k)
    (hf : ∀ a, (xorSum (f a)).getLsbD i = false)
    (hg : ∀ a, (xorSum (g a)).getLsbD i = true)
    (hs : ∀ S : Finset (Fin n), S.card ≤ t →
      SameDist (fun a => S.restrict (f a)) (fun a => S.restrict (g a))) :
    2^t ∣ Fintype.card R := by
  have d : (2 : ℤ)^(t+1) ∣
      (∑ a, ∏ j, (1 + term i (f a j))) - ∑ a, ∏ j, (1 + term i (g a j)) := by
    simp only [Finset.prod_one_add]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := R)),
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun S _ => ?_
    by_cases h : S.card ≤ t
    · obtain ⟨e, he⟩ := (hs S h).exists_equiv
      refine ⟨0, ?_⟩
      rw [mul_zero]
      apply sub_eq_zero.mpr
      refine Fintype.sum_equiv e _ _ fun a => Finset.prod_congr rfl fun j hj => ?_
      exact congrArg (term i) (congrFun (he a).symm ⟨j,hj⟩)
    exact dvd_sub (large i f S (by omega)) (large i g S (by omega))
  simp only [signs,hf,hg,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, mul_neg, sub_neg_eq_add, ← two_mul,
    pow_succ', mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at d
  exact_mod_cast d

private theorem odd_laws [Fintype R]
    {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}
    {b d : ℕ} (hb : 0 < b) (hd : 1 < d) (hk : b*d ≤ 2^k)
    (hc : CorrectA2BQ (b*d) G) (hs : IsNI G t) (ht : t ≤ n) :
    2^t ∣ d^n * Fintype.card R := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let E := addEncoding (n+1) (ZMod d)
  let A := fun s : ZMod d => (Fin 1 → E.Sharing s) × R
  have card (s : ZMod d) : Fintype.card (A s) = d^n * Fintype.card R := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one]
    rw [(addEncoding_isShareBijective _ _).card_sharing (by omega), ZMod.card]
    simp
  let e : A 0 ≃ A 1 := Fintype.equivOfCardEq ((card 0).trans (card 1).symm)
  let φ := fun z : ZMod d => BitVec.ofNat k (b*z.val)
  let f := fun (s : ZMod d) (a : A s) =>
    G.output (fun i j => φ ((a.1 i).1 j)) a.2 0
  have lt (z : ZMod d) : b*z.val < b*d := Nat.mul_lt_mul_of_pos_left z.val_lt hb
  have v (z : ZMod d) : (φ z).toNat = b*z.val :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ((lt z).trans_le hk))
  have val (s : ZMod d) (a : A s) : xorSum (f s a) = BitVec.ofNat k (b*s.val) := by
    apply BitVec.eq_of_toNat_eq
    unfold f
    rw [hc _ _ (by intro j; rw [v]; apply lt), v s]
    simp only [v, ← Finset.mul_sum]
    rw [Nat.mul_mod_mul_left, ← ZMod.val_natCast]
    simp only [Nat.cast_sum, ZMod.natCast_zmod_val]
    have h : ∑ j, (a.1 0).1 j = s := (a.1 0).2
    rw [h]
  have small : b < 2^k := (show b < b*d by simpa using Nat.mul_lt_mul_of_pos_left hd hb).trans_le hk
  obtain ⟨i,hi⟩ : ∃ i, (BitVec.ofNat k b).getLsbD i = true := by
    by_contra! h
    have z : BitVec.ofNat k b = 0 := BitVec.eq_of_getLsbD_eq fun j _ => by simp [h j]
    have := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
    change b = 0 at this
    omega
  rw [← card 0]
  refine two_pow_dvd_of_marginals i (f 0) (f 1 ∘ e) ?_ ?_ ?_
  · intro a
    simp [val]
  · intro a
    simpa [val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd] using hi
  intro S hS
  let P := S.image (G.out 0)
  have hp : P.card ≤ t := Finset.card_image_le.trans hS
  have priv : E.IsPrivate t := fun T hT => addEncoding_isPrivate n _ T (hT.trans ht)
  have h := (hs.sameDist_embedded priv φ P hp (fun _ => 0) (fun _ => 1)).comp
    (fun o (j : S) => o ⟨G.out 0 j,Finset.mem_image_of_mem _ j.property⟩)
  change SameDist (fun a => S.restrict (f 0 a)) (fun a => S.restrict (f 1 a)) at h
  intro y
  change count _ y * _ = count ((fun a => S.restrict (f 1 a)) ∘ e) y * _
  rw [count_comp_equiv]
  simpa only [card] using h y

/-- Assume `CorrectA2BQ q G` on `n+1` shares and NI at order `t`.
For `0 < q ≤ 2^k` with `q ∤ 2^k`, the tape size has at least
`min t n` factors of two. -/
theorem two_pow_dvd_card_of_isNI_a2bQ [Fintype R]
    {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}
    (hq : 0 < q) (hk : q ≤ 2^k) (ho : ¬q ∣ 2^k)
    (hc : CorrectA2BQ q G) (hs : IsNI G t) :
    2^(min t n) ∣ Fintype.card R := by
  obtain ⟨a,d,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hd : 1 < d := by
    by_contra! h
    have : d = 1 := by have := odd.pos; omega
    rw [this, mul_one] at e
    apply ho
    exact dvd_word_of_dvd_pow hk (show q ∣ 2^a from e ▸ dvd_rfl)
  subst q
  apply (odd.coprime_two_left.pow_left _ |>.pow_right n).dvd_of_dvd_mul_left
  exact odd_laws (by positivity) hd hk hc (hs.mono (min_le_left _ _)) (min_le_right _ _)

end Masking.PINIModQ
