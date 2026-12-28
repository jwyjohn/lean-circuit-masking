/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.AndCount.Words

/-!
# AND gates of masked additions and of conversions to Boolean masking

The numbers of input shares and output shares are `nI` and `nO`.

## Main statements

* `Masking.le_andCount_of_maskedAdd`: for `nI > 0`, a Boolean-masked addition of `k`-bit words has
  at least `k - 1` AND gates.
* `Masking.le_andCount_of_a2b_shares`: for `nI > 2 ^ e`, a bit-level conversion from arithmetic
  masking to Boolean masking has at least `2 ^ e * (k - 1 - e)` AND gates. More input shares permit
  a larger `e`. The value for `e + 1` is larger than the value for `e` when `e + 3 < k`.
* `Masking.le_andCount_of_a2b`: the case `e = 0`. For `nI ≥ 2`, the conversion has at least `k - 1`
  AND gates.
* `Masking.le_andCount_of_a2b_three`: the case `e = 1`. For `nI ≥ 3`, the conversion has at least
  `2 * k - 4` AND gates.
* `Masking.minCost_andCount_maskedAdd`: for `nI > 0` and `nO > 0`, correct masked additions attain
  the value `k - 1`.
* `Masking.minCost_andCount_a2b`: for `nI = 2` and `nO > 0`, correct conversions attain the value
  `k - 1`.

The statements about attained values have no security property.
The file `Masking.LowerBounds.AndCount.TrivialB2A` shows that correctness gives no positive bound
for the opposite conversion.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k nI nO : ℕ}

/-! ### Lower bounds -/

/-- The layout of two words: the bits of the first word, and then the bits of the second word. -/
private def twoWords (k : ℕ) : Fin 2 × Fin k ≃ Fin (k + k) where
  toFun p := if p.1 = 0 then Fin.castAdd k p.2 else Fin.natAdd k p.2
  invFun := Fin.addCases (fun b => (0, b)) fun b => (1, b)
  left_inv := by
    rintro ⟨i, b⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact Fin.addCases_left b
    · exact Fin.addCases_right b
  right_inv j := by
    induction j using Fin.addCases with
    | left b => simp only [Fin.addCases_left, ↓reduceIte]
    | right b =>
      simp only [Fin.addCases_right]
      rfl

/-- **Boolean-masked addition.** A bit-level circuit that adds two `k`-bit words with Boolean
masking has at least `k - 1` AND gates, for each positive number of input shares. -/
theorem le_andCount_of_maskedAdd (hI : 0 < nI)
    (c : MaskedCircuit boolSignature (Fin 2 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (xorEncoding nI k) (xorEncoding nO k)
      fun x _ => x 0 + x 1) : k - 1 ≤ c.andCount := by
  let s (p : Fin 2 × Fin k) (l : Fin nI) : Option (Fin (k + k)) :=
    if l = ⟨0, hI⟩ then some (twoWords k p) else none
  obtain ⟨C, hC, hF⟩ := exists_circuit_of_implements_packWords c h s 0
  rw [← hC]
  have word (z : Fin (k + k) → Bool) (i : Fin 2) :
      (xorEncoding nI k).decode (wordShares (fun p l => (s p l).elim false z) i) =
        BitVec.ofFnLE fun b => z (twoWords k (i, b)) := by
    ext b hb
    refine (getElem_xorSum_wordShares _ i b hb).trans ?_
    rw [BitVec.getElem_ofFnLE]
    refine Eq.trans ?_ (boolEncoding_decode_single ⟨0, hI⟩ _)
    congr 1
    funext l
    dsimp only [s]
    split <;> rfl
  refine le_andGates_of_computes_addBits fun z => (hF z).trans (funext fun j => ?_)
  exact congrArg (fun w : BitVec k => w[j]) (congrArg₂ (· + ·) (word z 0) (word z 1))

/-- **Conversion from arithmetic masking to Boolean masking, with many shares.** A bit-level
circuit that converts an arithmetic sharing modulo `2 ^ k` with more than `2 ^ e` shares into a
Boolean sharing has at least `2 ^ e * (k - 1 - e)` AND gates.

The proof sets the low `k - 1 - e` bits of the first `2 ^ e` shares and bit `e` of the next share to
different variables. It sets all other bits to zero. The largest value of the sum of the shares is
`2 ^ (k - 1)`. Only the assignment with all variables equal to one gives this value. Thus the top
bit of the sum is the product of all variables. -/
theorem le_andCount_of_a2b_shares (e : ℕ) (hI : 2 ^ e < nI)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding nI (BitVec k))
      (xorEncoding nO k) fun x => x) : 2 ^ e * (k - 1 - e) ≤ c.andCount := by
  rcases Nat.eq_zero_or_pos (k - 1 - e) with hj | hj
  · rw [hj, Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨j, rfl⟩ : ∃ j, k = e + j + 1 := ⟨k - 1 - e, by omega⟩
  rw [show e + j + 1 - 1 - e = j by omega]
  let s (p : Fin 1 × Fin (e + j + 1)) (l : Fin nI) : Option (Fin (2 ^ e * j + 1)) :=
    if hl : l.val < 2 ^ e ∧ p.2.val < j then
      some (Fin.castSucc (finProdFinEquiv (⟨l, hl.1⟩, ⟨p.2, hl.2⟩)))
    else if l.val = 2 ^ e ∧ p.2.val = e then some (Fin.last _) else none
  obtain ⟨C, hC, hF⟩ := exists_circuit_of_implements_packWords c h s 0
  rw [← hC]
  let W (z : Fin (2 ^ e * j + 1) → Bool) (l : Fin nI) : BitVec (e + j + 1) :=
    wordShares (fun p l => (s p l).elim false z) 0 l
  have bit (z) (l : Fin nI) (b : ℕ) (hb : b < e + j + 1) :
      (W z l)[b] = (s (0, ⟨b, hb⟩) l).elim false z := getElem_wordShares _ 0 l b hb
  -- The largest value of each share.
  let M (l : ℕ) : ℕ := if l < 2 ^ e then 2 ^ j - 1 else if l = 2 ^ e then 2 ^ e else 0
  have hM (l : Fin nI) : (W (fun _ => true) l).toNat = M l := by
    have hlt : M l < 2 ^ (e + j + 1) := by
      have h₁ : 2 ^ j ≤ 2 ^ (e + j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h₂ : 2 ^ e < 2 ^ (e + j + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have h₃ := Nat.two_pow_pos j
      dsimp only [M]
      split_ifs <;> omega
    have hw : W (fun _ => true) l = BitVec.ofNat _ (M l) := by
      ext b hb
      rw [bit, ← BitVec.getLsbD_eq_getElem hb, BitVec.getLsbD_ofNat, decide_eq_true hb,
        Bool.true_and]
      dsimp only [s, M]
      by_cases h₁ : l.val < 2 ^ e
      · by_cases h₂ : b < j
        · simp [h₁, h₂, Nat.testBit_two_pow_sub_one]
        · simp [h₁, h₂, Nat.testBit_two_pow_sub_one, h₁.ne]
      · by_cases h₂ : l.val = 2 ^ e
        · by_cases h₃ : b = e
          · simp [h₂, h₃]
          · simp [h₂, h₃, Ne.symm h₃]
        · simp [h₁, h₂]
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hsum : ∑ l, (W (fun _ => true) l).toNat = 2 ^ (e + j) := by
    obtain ⟨r, rfl⟩ : ∃ r, nI = 2 ^ e + 1 + r := ⟨nI - (2 ^ e + 1), by omega⟩
    have h₁ (l : ℕ) (hl : l ∈ Finset.range (2 ^ e)) : M l = 2 ^ j - 1 :=
      ite_eq_left (Finset.mem_range.mp hl)
    have h₂ : M (2 ^ e) = 2 ^ e := by simp [M]
    have h₃ (l : ℕ) (_ : l ∈ Finset.range r) : M (2 ^ e + 1 + l) = 0 := by
      dsimp only [M]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hM]
    rw [Fin.sum_univ_eq_sum_range M, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_congr rfl h₁, Finset.sum_eq_zero h₃, h₂, Finset.sum_const, Finset.card_range,
      smul_eq_mul, Nat.add_zero, Nat.mul_sub, Nat.mul_one, pow_add]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j))
  have hle (z) (l : Fin nI) : (W z l).toNat ≤ (W (fun _ => true) l).toNat := by
    have hw : W z l = W z l &&& W (fun _ => true) l := by
      ext b hb
      rw [BitVec.getElem_and, bit, bit]
      cases s (0, ⟨b, hb⟩) l <;> simp
    rw [hw, BitVec.toNat_and]
    exact Nat.and_le_right
  -- The top bit of the sum is the product of all variables.
  refine Nat.le_of_succ_le_succ (le_andGates_of_eval_eq_true_iff (Fin.last (e + j)) fun z => ?_)
  have hv : (∑ l, W z l).toNat = ∑ l, (W z l).toNat := by
    rw [toNat_sum_words]
    refine Nat.mod_eq_of_lt ((Finset.sum_le_sum fun l _ => hle z l).trans_lt ?_)
    rw [hsum]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have htop : C.eval boolInterp z (Fin.last (e + j)) = (∑ l, (W z l).toNat).testBit (e + j) := by
    rw [← hv]
    exact congrFun (hF z) (Fin.last (e + j))
  rw [htop]
  constructor
  · intro ht
    have hge : ∑ l, (W (fun _ => true) l).toNat ≤ ∑ l, (W z l).toNat :=
      hsum.trans_le (Nat.ge_two_pow_of_testBit ht)
    have heq := (Finset.sum_eq_sum_iff_of_le fun l _ => hle z l).mp
      ((Finset.sum_le_sum fun l _ => hle z l).antisymm hge)
    have ones (l : Fin nI) (b : ℕ) (hb : b < e + j + 1) (i) (hi : s (0, ⟨b, hb⟩) l = some i) :
        z i = true := by
      have hw := BitVec.eq_of_toNat_eq (heq l (Finset.mem_univ l))
      have hb' := congrArg (fun w : BitVec (e + j + 1) => w[b]) hw
      simpa only [bit, hi, Option.elim_some] using hb'
    intro i
    induction i using Fin.lastCases with
    | last => exact ones ⟨2 ^ e, hI⟩ e (by omega) _ (by simp [s])
    | cast i =>
      obtain ⟨⟨l, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact ones ⟨l, l.isLt.trans hI⟩ b (by omega) _ (by simp [s])
  · intro ht
    rw [show z = fun _ => true from funext ht, hsum, Nat.testBit_two_pow_self]

/-- **Conversion from arithmetic masking to Boolean masking.** A bit-level circuit that converts an
arithmetic sharing modulo `2 ^ k` with two or more shares into a Boolean sharing has at least
`k - 1` AND gates.

A bound that is valid for all widths needs the hypothesis `2 ≤ nI`: with one input share the
conversion is the identity. For `k ≤ 1` the bound is zero. -/
theorem le_andCount_of_a2b (hI : 2 ≤ nI)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding nI (BitVec k))
      (xorEncoding nO k) fun x => x) : k - 1 ≤ c.andCount := by
  simpa using le_andCount_of_a2b_shares 0 hI c h

/-- **Conversion with three or more arithmetic shares.** The circuit has at least `2 * k - 4` AND
gates. For `k ≥ 4` this is more than the value `k - 1` for two shares. -/
theorem le_andCount_of_a2b_three (hI : 3 ≤ nI)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding nI (BitVec k))
      (xorEncoding nO k) fun x => x) : 2 * k - 4 ≤ c.andCount := by
  have h := le_andCount_of_a2b_shares 1 hI c h
  omega

/-! ### The value `k - 1` is attained by correct circuits -/

/-- For positive numbers of input shares and output shares, the smallest number of AND gates of a
correct Boolean-masked addition is `k - 1`. The statement has no security property. -/
theorem minCost_andCount_maskedAdd (hI : 0 < nI) (hO : 0 < nO) (k : ℕ) :
    minCost (fun c : MaskedCircuit boolSignature (Fin 2 × Fin k) (Fin 1 × Fin k) nI nO =>
      c.WellFormed ∧ Implements (c.toGadget boolInterp).packWords (xorEncoding nI k)
        (xorEncoding nO k) fun x _ => x 0 + x 1)
      (fun c => c.andCount) = (k - 1 : ℕ) := by
  apply le_antisymm
  · obtain ⟨C, hC, hF⟩ := exists_circuit_addBits k
    let F (s : Fin 2 × Fin k → Bool) (p : Fin 1 × Fin k) : Bool :=
      ((BitVec.ofFnLE fun b => s (0, b)) + BitVec.ofFnLE fun b => s (1, b))[p.2]
    have hF' : C.Computes boolInterp fun z j =>
        F (fun i => z (twoWords k i)) ((Equiv.uniqueProd (Fin k) (Fin 1)).symm j) := hF
    obtain ⟨c, hw, _, ha, hc⟩ := exists_implements_of_computes (nI := nI) hO _ _ hF'
    rw [← hC, ← ha]
    exact minCost_le (cost := fun c : MaskedCircuit boolSignature (Fin 2 × Fin k)
      (Fin 1 × Fin k) nI nO => c.andCount) ⟨hw, (implements_packWords_xor_iff _ _).mpr hc⟩
  · exact le_minCost_iff.mpr fun c hc => by exact_mod_cast le_andCount_of_maskedAdd hI c hc.2

/-- For two arithmetic input shares and a positive number of output shares, the smallest number of
AND gates of a correct conversion from arithmetic masking to Boolean masking is `k - 1`. The
statement has no security property. -/
theorem minCost_andCount_a2b (hO : 0 < nO) (k : ℕ) :
    minCost (fun c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 nO =>
      c.WellFormed ∧ Implements (c.toGadget boolInterp).packWords (addEncoding 2 (BitVec k))
        (xorEncoding nO k) fun x => x)
      (fun c => c.andCount) = (k - 1 : ℕ) := by
  apply le_antisymm
  · obtain ⟨C, hC, hF⟩ := exists_circuit_addBits k
    let feed : Fin (k + k) → List ((Fin 1 × Fin k) × Fin 2) :=
      Fin.addCases (fun b => [((0, b), 0)]) fun b => [((0, b), 1)]
    obtain ⟨c, hw, _, _, ha, ho⟩ := exists_maskedCircuit (nO := nO) C feed
      (fun (p : Fin 1 × Fin k) j => if j = ⟨0, hO⟩ then some p.2 else none)
    rw [← hC, ← ha]
    refine minCost_le (cost := fun c : MaskedCircuit boolSignature (Fin 1 × Fin k)
      (Fin 1 × Fin k) 2 nO => c.andCount) ⟨hw, fun x r q => ?_⟩
    obtain rfl : q = 0 := Subsingleton.elim _ _
    -- The input bits of the adder are the bits of the two arithmetic shares.
    let z (i : Fin (k + k)) : Bool :=
      ((feed i).map fun p => bitShares x p.1 p.2).foldr Bool.xor false
    have hz₀ : (BitVec.ofFnLE fun b => z (Fin.castAdd k b)) = x 0 0 := by
      ext b hb
      simp only [z, feed, BitVec.getElem_ofFnLE, Fin.addCases_left, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Bool.xor_false]
      rfl
    have hz₁ : (BitVec.ofFnLE fun b => z (Fin.natAdd k b)) = x 0 1 := by
      ext b hb
      simp only [z, feed, BitVec.getElem_ofFnLE, Fin.addCases_right, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Bool.xor_false]
      rfl
    have hv (b : Fin k) : C.eval boolInterp z b = (x 0 0 + x 0 1)[b] := by
      rw [← hz₀, ← hz₁]
      exact congrFun (hF z) b
    have output (b : Fin k) : (c.toGadget boolInterp).output (bitShares x) r (0, b) =
        fun j => if j = ⟨0, hO⟩ then (x 0 0 + x 0 1)[b] else false := by
      funext j
      refine (ho (bitShares x) r (0, b) j).trans ?_
      split
      · exact hv b
      · rfl
    change xorSum (wordShares ((c.toGadget boolInterp).output (bitShares x) r) 0) = ∑ l, x 0 l
    rw [Fin.sum_univ_two]
    ext b hb
    rw [getElem_xorSum_wordShares, output, boolEncoding_decode_single]
    rfl
  · exact le_minCost_iff.mpr fun c hc => by exact_mod_cast le_andCount_of_a2b le_rfl c hc.2

end Masking
