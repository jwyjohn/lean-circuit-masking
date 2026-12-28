/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.Bit
public import Masking.Explore.RandomFreeB2A.Word

/-!
# A non-interfering conversion needs randomness

The circuits `bitB2A` and `wordB2A` are first-order probing secure without randomness.
This file shows that no conversion from Boolean masking to arithmetic masking modulo `2 ^ k` with
`2 ≤ k` and without randomness is 1-non-interfering. The word model has two or more input shares, and
the bit model has two. The statements hold for each gadget. They do not depend on the gates or on
the number of gates. For `k = 1` such a conversion exists.

## The reason

Without randomness, a probe has one value for each input. If one share of each input sharing is
sufficient for the simulation of a probe, then the probed wire uses at most one share of each
input sharing.

* **Word model.** The word has one input sharing. Thus each output share uses at most one share of the
  word. Vary two shares `u` and `v`. A sum of such functions `F` obeys
  `F(0, 0) + F(1, 1) = F(0, 1) + F(1, 0)`. But the secret `u ⊕ v` gives `0 = 2`, which is false for
  `2 ≤ k`.
* **Bit model.** Each input bit has its own sharing. Thus the simulator of one probe can use one share
  for each input bit, and the sum argument for words does not apply directly. The proof varies the
  two shares of the input bit 0 only, and all other shares are 0. Then each output bit uses at
  most one of the two variables. The XOR of the two output bits at the position 1 is the carry
  from the position 0. The four values of a carry have the XOR 1 (`carry_mixed`), but the four values
  of each output bit have the XOR 0.

## Main statements

* `Masking.RandomFreeB2A.not_isNI_of_subsingleton`: the word model, for each number of input
  shares (two or more) and each number of output shares.
* `Masking.RandomFreeB2A.not_isNI_bits_of_subsingleton`: the bit model with two shares.
* `Masking.RandomFreeB2A.one_le_niComplexity_randCount`: a 1-NI conversion of a `k`-bit word with
  `2 ≤ k` needs one random word or more. `niComplexity_randCount_le_two` gives the upper bound 2 for
  circuits. For gadgets one random word is sufficient (`wordB2A_refresh_isSNI` in
  `Masking.Explore.RandomFreeB2A.Composition`).
* `Masking.RandomFreeB2A.wiring_one_implements`: the bound `2 ≤ k` is necessary. For `k = 1` the
  two encodings are equal, and a gadget without gates is a conversion.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {k : ℕ}

/-! ### Non-interference without randomness -/

/-- Without randomness, each wire of a 1-NI gadget uses at most one share of each input. -/
theorem share_local_of_isNI {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R] [Subsingleton R]
    [DecidableEq V] {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t) (ht : 1 ≤ t) (w : W) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ 1) ∧
      ∀ x x', AgreeOn S x x' → ∀ r, G.wire w x r = G.wire w x' r := by
  obtain ⟨S, hS, hs⟩ := h {w} (by simpa using ht)
  refine ⟨S, fun i => by simpa using hS i, fun x x' hx r => ?_⟩
  obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
  have := congrFun (he r) ⟨w, Finset.mem_singleton_self w⟩
  rw [Subsingleton.elim (e r) r] at this
  exact this.symm

/-- A set with at most one element does not contain two different elements. -/
theorem notMem_or_notMem_of_card_le_one {α : Type*} {S : Finset α} (hS : S.card ≤ 1) {a b : α}
    (hab : a ≠ b) : a ∉ S ∨ b ∉ S := by
  by_contra h
  push Not at h
  exact hab (Finset.card_le_one.mp hS a h.1 b h.2)

/-! ### The word model -/

section Word

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The input sharing `i₀` has the shares `u, v, 0, …, 0`. Each other share is 0. -/
def twoShares (i₀ : ι) (u v : BitVec k) (i : ι) (j : Fin (n + 2)) : BitVec k :=
  if i = i₀ then (if j = 0 then u else if j = 1 then v else 0) else 0

theorem xorSum_const_zero (n : ℕ) : xorSum (fun _ : Fin n => (0 : BitVec k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorSum_succ, ih]; simp

theorem decode_twoShares (i₀ : ι) (u v : BitVec k) :
    (xorEncoding (n + 2) k).decode (twoShares i₀ u v i₀) = u ^^^ v := by
  have h (j : Fin n) : twoShares (n := n) i₀ u v i₀ j.succ.succ = 0 := by
    have h₀ : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h₁ : j.succ.succ ≠ 1 := fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e)
    simp [twoShares, h₀, h₁]
  change xorSum _ = _
  rw [xorSum_succ, xorSum_succ]
  simp only [h, xorSum_const_zero]
  simp [twoShares]

theorem agreeOn_twoShares {S : ι → Finset (Fin (n + 2))} {i₀ : ι} {u v u' v' : BitVec k}
    (hu : 0 ∈ S i₀ → u = u') (hv : 1 ∈ S i₀ → v = v') :
    AgreeOn S (twoShares i₀ u v) (twoShares i₀ u' v') := by
  intro i j hj
  by_cases hi : i = i₀
  · subst hi
    by_cases h₀ : j = 0
    · subst h₀
      simp [twoShares, hu hj]
    · by_cases h₁ : j = 1
      · subst h₁
        simp [twoShares, hv hj]
      · simp [twoShares, h₀, h₁]
  · simp [twoShares, hi]

/-- **A conversion without randomness is not 1-NI in the word model.** The theorem holds for each
gadget whose type of random values has one element, for two or more input shares, and for each
number of output shares. -/
theorem not_isNI_of_subsingleton {R W : Type*} {nO : ℕ} [Nonempty ι] [Fintype R] [Subsingleton R]
    [Nonempty R] (G : Gadget ι ι (n + 2) nO (BitVec k) R W)
    (hG : Implements G (xorEncoding (n + 2) k) (addEncoding nO (BitVec k)) (fun s => s))
    (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t) : ¬ IsNI G t := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r⟩ := ‹Nonempty R›
  let F (u v : BitVec k) (j : Fin nO) : BitVec k := G.wire (G.out i₀ j) (twoShares i₀ u v) r
  have sum (u v : BitVec k) : ∑ j, F u v j = u ^^^ v :=
    (hG (twoShares i₀ u v) r i₀).trans (decode_twoShares i₀ u v)
  have mixed (j : Fin nO) : F 0 0 j + F 1 1 j = F 0 1 j + F 1 0 j := by
    obtain ⟨S, hS, hs⟩ := share_local_of_isNI h ht (G.out i₀ j)
    rcases notMem_or_notMem_of_card_le_one (hS i₀) (show (0 : Fin (n + 2)) ≠ 1 by simp) with hm | hm
    · have e (u u' v : BitVec k) : F u v j = F u' v j :=
        hs _ _ (agreeOn_twoShares (fun h => absurd h hm) fun _ => rfl) r
      rw [e 0 1 0, e 1 0 1, add_comm]
    · have e (u v v' : BitVec k) : F u v j = F u v' j :=
        hs _ _ (agreeOn_twoShares (fun _ => rfl) fun h => absurd h hm) r
      rw [e 0 0 1, e 1 1 0]
  have total : (0 : BitVec k) = 1 + 1 := by
    have e := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => mixed j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum, sum, sum, sum] at e
    simpa using e
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have e := congrArg BitVec.toNat total
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
    Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at e

end Word

/-- The random values of a circuit with `randCount = 0`. -/
theorem subsingleton_rand {σ : Signature.{0}} {ι κ V : Type*} {nI nO : ℕ}
    {c : MaskedCircuit σ ι κ nI nO} (h : c.randCount = 0) :
    Subsingleton (Fin c.randCount → V) := by
  rw [h]
  infer_instance

/-- The word-level conversion without randomness is not 1-NI for two or more bits. -/
theorem wordB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) : ¬ IsNI ((wordB2A k).toGadget (wordInterp k)) 1 :=
  have := subsingleton_rand (V := BitVec k) (wordB2A_randCount k)
  not_isNI_of_subsingleton _ (wordB2A_implements k) hk le_rfl

/-- A 1-NI conversion of a word with two or more bits needs one random word or more. The theorem
holds for each gate basis on words. -/
theorem one_le_niComplexity_randCount {σ : Signature.{0}} (I : Interpretation σ (BitVec k))
    (hk : 2 ≤ k) :
    1 ≤ niComplexity I (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1
      (fun c : MaskedCircuit σ (Fin 1) (Fin 1) 2 2 => c.randCount) := by
  refine le_minCost_iff.mpr fun c hc => ?_
  have h : c.randCount ≠ 0 := fun h0 => by
    have := subsingleton_rand (V := BitVec k) h0
    exact not_isNI_of_subsingleton _ hc.2.1 hk le_rfl hc.2.2
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

/-- Two random words are sufficient for a 1-NI conversion: the circuit `goubinSNI`. This bound is not
the smallest number: the gadget of `wordB2A_refresh_isSNI` has one random word. That theorem is for a
composition of two gadgets, and `niComplexity` needs one circuit. -/
theorem niComplexity_randCount_le_two (k : ℕ) :
    niComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1
      (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 => c.randCount) ≤ 2 :=
  minCost_le (a := goubinSNI k) ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
    (goubinSNI_buildOk k), goubinSNI_implements k, (goubinSNI_isSNI k).isNI⟩

/-- For one bit, the gadget without gates is a conversion. It uses no randomness, and it is NI for
each order (`isNI_wiring`). Thus the condition `2 ≤ k` is necessary. -/
theorem wiring_one_implements :
    Implements (Gadget.wiring (Fin 1) 2 (BitVec 1)) (xorEncoding 2 1) (addEncoding 2 (BitVec 1))
      (fun s => s) := by
  intro x r i
  simp only [addEncoding, xorEncoding, Gadget.output_wiring, xorSum_two, Fin.sum_univ_two]
  exact BitVec.add_eq_xor

/-! ### The bit model -/

/-- The input bit 0 has the shares `u` and `v`. Each other share is 0. -/
def twoShareBits (u v : Bool) (i : Fin k) (j : Fin 2) : Bool :=
  if i.val = 0 then (if j = 0 then u else v) else false

theorem agreeOn_twoShareBits {S : Fin k → Finset (Fin 2)} (hk : 0 < k) {u v u' v' : Bool}
    (hu : 0 ∈ S ⟨0, hk⟩ → u = u') (hv : 1 ∈ S ⟨0, hk⟩ → v = v') :
    AgreeOn S (twoShareBits u v) (twoShareBits u' v') := by
  intro i j hj
  by_cases hi : i.val = 0
  · obtain rfl : i = ⟨0, hk⟩ := Fin.ext hi
    match j with
    | 0 => simp [twoShareBits, hu hj]
    | 1 => simp [twoShareBits, hv hj]
  · simp [twoShareBits, hi]

/-- The carry `a ∧ b` of two functions with `a ⊕ b = u ⊕ v` that use one variable each. -/
theorem carry_mixed {a b : Bool → Bool → Bool}
    (ha : (∀ u u' v, a u v = a u' v) ∨ ∀ u v v', a u v = a u v')
    (hb : (∀ u u' v, b u v = b u' v) ∨ ∀ u v v', b u v = b u v')
    (h : ∀ u v, (a u v ^^ b u v) = (u ^^ v)) :
    ((a false false && b false false) ^^ (a true true && b true true) ^^
      (a false true && b false true) ^^ (a true false && b true false)) = true := by
  have h₀ := h false false
  have h₁ := h false true
  have h₂ := h true false
  have h₃ := h true true
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha true false, hb true false] at h₂
    exact absurd (h₀.symm.trans h₂) (by decide)
  · rw [ha true false true, hb true true false] at h₃ ⊢
    rw [hb false true false] at h₁ ⊢
    rw [ha true false false] at h₂ ⊢
    revert h₀ h₁ h₂ h₃
    generalize a false false = p
    generalize a false true = q
    generalize b false false = c
    generalize b true false = d
    revert p q c d
    decide
  · rw [ha true true false, hb true false true] at h₃ ⊢
    rw [ha false true false] at h₁ ⊢
    rw [hb true false false] at h₂ ⊢
    revert h₀ h₁ h₂ h₃
    generalize a false false = p
    generalize a true false = q
    generalize b false false = c
    generalize b false true = d
    revert p q c d
    decide
  · rw [ha false true false, hb false true false] at h₁
    exact absurd (h₀.symm.trans h₁) (by decide)

/-- **A conversion without randomness is not 1-NI in the bit model.** -/
theorem not_isNI_bits_of_subsingleton {R W : Type*} [Fintype R] [Subsingleton R] [Nonempty R]
    (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) (hG : ImplementsB2ABits G) (hk : 2 ≤ k) {t : ℕ}
    (ht : 1 ≤ t) : ¬ IsNI G t := by
  intro h
  obtain ⟨r⟩ := ‹Nonempty R›
  have h0 : 0 < k := by omega
  let F (i : Fin k) (j : Fin 2) (u v : Bool) : Bool := G.wire (G.out i j) (twoShareBits u v) r
  have one (i : Fin k) (j : Fin 2) :
      (∀ u u' v, F i j u v = F i j u' v) ∨ ∀ u v v', F i j u v = F i j u v' := by
    obtain ⟨S, hS, hs⟩ := share_local_of_isNI h ht (G.out i j)
    rcases notMem_or_notMem_of_card_le_one (hS ⟨0, h0⟩) (show (0 : Fin 2) ≠ 1 by decide) with hm | hm
    · exact .inl fun u u' v =>
        hs _ _ (agreeOn_twoShareBits h0 (fun h => absurd h hm) fun _ => rfl) r
    · exact .inr fun u v v' =>
        hs _ _ (agreeOn_twoShareBits h0 (fun _ => rfl) fun h => absurd h hm) r
  -- Bits 0 and 1 of the equation `A + B = s`.
  have eq (u v : Bool) : packBits (fun i => F i 0 u v) + packBits (fun i => F i 1 u v) =
      packBits fun i => (boolEncoding 2).decode (twoShareBits u v i) := by
    have e := hG (twoShareBits u v) r
    simp only [addEncoding, Fin.sum_univ_two] at e
    exact e
  have bit₀ (u v : Bool) : (F ⟨0, h0⟩ 0 u v ^^ F ⟨0, h0⟩ 1 u v) = (u ^^ v) := by
    have e := congrArg (·.getLsbD 0) (eq u v)
    simp only [getLsbD_add_eq_carry _ _ 0 h0, getLsbD_packBits _ 0 h0, BitVec.carry_zero] at e
    simpa [boolEncoding, twoShareBits] using e
  have bit₁ (u v : Bool) : (F ⟨1, hk⟩ 0 u v ^^ F ⟨1, hk⟩ 1 u v) =
      (F ⟨0, h0⟩ 0 u v && F ⟨0, h0⟩ 1 u v) := by
    have e := congrArg (·.getLsbD 1) (eq u v)
    simp only [getLsbD_add_eq_carry _ _ 1 hk, getLsbD_packBits _ 1 hk, carry_succ_eq_majority,
      getLsbD_packBits _ 0 h0, BitVec.carry_zero] at e
    simp only [boolEncoding, twoShareBits, one_ne_zero, ite_false, List.ofFn_succ, List.ofFn_zero,
      List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.and_false, Bool.or_false] at e
    revert e
    generalize F ⟨1, hk⟩ 0 u v = p
    generalize F ⟨1, hk⟩ 1 u v = q
    generalize (F ⟨0, h0⟩ 0 u v && F ⟨0, h0⟩ 1 u v) = c
    revert p q c
    decide
  have hc := carry_mixed (one ⟨0, h0⟩ 0) (one ⟨0, h0⟩ 1) bit₀
  simp only [← bit₁] at hc
  -- The four values of bit 1 cancel, because each function uses one variable only.
  have cancel (j : Fin 2) : (F ⟨1, hk⟩ j false false ^^ F ⟨1, hk⟩ j true true ^^
      F ⟨1, hk⟩ j false true ^^ F ⟨1, hk⟩ j true false) = false := by
    rcases one ⟨1, hk⟩ j with e | e
    · rw [e true false true, e true false false]
      cases F ⟨1, hk⟩ j false false <;> cases F ⟨1, hk⟩ j false true <;> rfl
    · rw [e true true false, e false true false]
      cases F ⟨1, hk⟩ j false false <;> cases F ⟨1, hk⟩ j true false <;> rfl
  have c₀ := cancel 0
  have c₁ := cancel 1
  revert hc c₀ c₁
  generalize F ⟨1, hk⟩ 0 false false = p₀
  generalize F ⟨1, hk⟩ 0 true true = p₁
  generalize F ⟨1, hk⟩ 0 false true = p₂
  generalize F ⟨1, hk⟩ 0 true false = p₃
  generalize F ⟨1, hk⟩ 1 false false = q₀
  generalize F ⟨1, hk⟩ 1 true true = q₁
  generalize F ⟨1, hk⟩ 1 false true = q₂
  generalize F ⟨1, hk⟩ 1 true false = q₃
  revert p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃
  decide

/-- The bit-level conversion without randomness is not 1-NI for two or more bits. -/
theorem bitB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) : ¬ IsNI ((bitB2A k).toGadget boolInterp) 1 :=
  have := subsingleton_rand (V := Bool) (bitB2A_randCount k)
  not_isNI_bits_of_subsingleton _ (bitB2A_implements k) hk le_rfl

end Masking.RandomFreeB2A
