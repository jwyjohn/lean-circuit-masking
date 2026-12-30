/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Addition
public import Masking.Explore.PINIModQ.Conversion
public import Masking.LowerBounds.AndCount.Words
public import Masking.Security.Folklore.XorSum

/-!
# Exact width conditions for the sign test

The natural value matters even when distinct residues have the same
word representation. The criterion applies to any implementation.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ

variable {n k q : ℕ}

/-- If no sum reaches the modulus, the decoder computes word addition. -/
theorem wide_modulus (n k q : ℕ) (h : n * (2 ^ k - 1) < q) :
    residueEncoding n k q = addEncoding n (BitVec k) := by
  apply congrArg Encoding.mk
  funext x
  have bound : (∑ i, (x i).toNat) < q := by
    refine lt_of_le_of_lt ?_ h
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (x i).toNat ≤ 2 ^ k - 1 by have := (x i).isLt; omega)
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt bound, BitVec.toNat_ofNat, toNat_sum_words]

/-- The full word modulus acts as zero in the subtraction. -/
theorem conditionalSub_word (s : BitVec k) : conditionalSub (2 ^ k) s = s := by
  have h : BitVec.ofNat k (2 ^ k) = 0 := by
    exact BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat ..).trans (Nat.mod_self _))
  simp [conditionalSub, h]

/-- In the open gap the sign test maps each word below the modulus
to a strictly positive word below the modulus. -/
theorem conditionalSub_gap (small : q < 2 ^ k) (large : 2 ^ k < 2 * q)
    (s : BitVec k) (hs : s.toNat < q) :
    0 < (conditionalSub q s).toNat ∧ (conditionalSub q s).toNat < q := by
  have v := (BitVec.toNat_ofNat q k).trans (Nat.mod_eq_of_lt small)
  have sub := BitVec.toNat_sub_of_lt (show s < BitVec.ofNat k q by
    rwa [BitVec.lt_def, v])
  rw [v] at sub
  simp only [conditionalSub, BitVec.msb_eq_true_iff_two_mul_ge]
  split <;> omega

/-- Exact residue addition for all valid Boolean operands and tapes. -/
def CorrectSum {R W : Type*} (G : Gadget (Fin 2) (Fin 1) n n (BitVec k) R W) (q : ℕ) : Prop :=
  ∀ x ρ i, ResidueOperands q x →
    (xorSum (G.output x ρ i)).toNat = ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q

/-- Exact width criterion for any implementation of addition and one sign test. -/
theorem addition_width_iff {R W : Type*} [Nonempty R]
    {G : Gadget (Fin 2) (Fin 1) n n (BitVec k) R W} (hq : 0 < q)
    (impl : 0 < n → Implements G (xorEncoding n k) (xorEncoding n k)
      (fun s _ => conditionalSub q (s 0 + s 1))) :
    CorrectSum G q ↔ n = 0 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k := by
  cases n with
  | zero => simp [CorrectSum]
  | succ n =>
    have eq (x ρ i) : xorSum (G.output x ρ i) =
        conditionalSub q (xorSum (x 0) + xorSum (x 1)) := impl (by omega) x ρ i
    constructor
    · intro good
      obtain ⟨ρ⟩ := ‹Nonempty R›
      have test (a b : BitVec k) (ha : a.toNat < q) (hb : b.toNat < q) :
          (conditionalSub q (a+b)).toNat = (a.toNat + b.toNat) % q := by
        obtain ⟨u, hu⟩ := xorEncoding_isSurjective n k a
        obtain ⟨v, hv⟩ := xorEncoding_isSurjective n k b
        change xorSum u = a at hu
        change xorSum v = b at hv
        have h := good ![u,v] ρ 0 (by
          intro i
          fin_cases i
          · exact hu.symm ▸ ha
          · exact hv.symm ▸ hb)
        simpa [eq, hu, hv] using h
      by_contra! bad
      by_cases small : q < 2 ^ k
      · have h := (conditionalSub_gap small bad.2.2.1 0 hq).1
        have z : (conditionalSub q (0 : BitVec k)).toNat = 0 := by simpa using test 0 0 hq hq
        omega
      have hk := Nat.one_lt_two_pow bad.2.1
      have over : 2 ^ k < q := by omega
      let a := BitVec.ofNat k (2 ^ k - 1)
      let b := BitVec.ofNat k 1
      have bound := (conditionalSub q (a + b)).isLt
      rw [test a b (a.isLt.trans over) (b.isLt.trans over)] at bound
      simp only [a,b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk,
        Nat.mod_eq_of_lt (show 2^k-1 < 2^k by omega),
        Nat.sub_add_cancel (show 1 ≤ 2^k by omega),Nat.mod_eq_of_lt over] at bound
      exact lt_irrefl _ bound
    · intro h x ρ i hx
      rw [eq]
      rcases h with h | rfl | fit | rfl
      · omega
      · have z (w : BitVec 0) : w.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ w.isLt)
        simp only [z,add_zero,Nat.zero_mod]
      · exact conditionalSub_add hq fit _ _ (hx 0) (hx 1)
      · rw [conditionalSub_word,BitVec.toNat_add]

end Masking.PINIModQ
