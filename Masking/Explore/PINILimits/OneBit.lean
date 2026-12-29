/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight

/-!
# A first-order PINI arithmetic to Boolean conversion with one random bit

For the order `n` with `n + 1` shares, a PINI conversion needs `(2 ^ (k - 1)) ^ n` random values, in
the two directions (`Masking.PINILimits.isLeast_card_isPINI_b2a`,
`Masking.PINILimits.isLeast_card_isPINI_a2b`). A natural candidate for an order `t < n` is
`(2 ^ (k - 1)) ^ t`. This file shows that the candidate is false for the arithmetic to Boolean
direction for `k ≥ 3`. With at least `k` shares of `k ≥ 2` bits, order one needs one random bit.

## The conversion

Let `E = (x₀ + … + xₙ) ⊕ (x₀ ⊕ … ⊕ xₙ)`. The word `E` is even. Let `ρ` be one random bit.
The output share `j` is `xⱼ` with the bit `j` changed if and only if `ρ ⊕ Eⱼ` is one, for `1 ≤ j ≤ n`.
The output share `0` is the secret XOR the other output shares. For `k ≤ n + 1` this is `x₀` with all
bits `1, …, k - 1` changed if and only if `ρ` is one.

For `k ≤ n + 1` each output share has at most two possible values for a fixed input.
Its distribution depends only on the input share at the same index. At positive indices
`j ≥ k` the output equals the input. Each index in `1, …, k - 1` uses the same random bit
in its own bit position.

For Boolean to arithmetic with at least two shares, order one needs `2 ^ (k - 1)` random values
(`Masking.PINILimits.isLeast_card_isPINI_one_b2a`). This exceeds two when `k ≥ 3`.

## Main statements

* `Masking.PINILimits.oneBitA2B_implements`, `Masking.PINILimits.oneBitA2B_isPINI`
* `Masking.PINILimits.isLeast_card_isPINI_one_a2b`: for `2 ≤ k ≤ n + 1`, the least random space of a
  1-PINI arithmetic to Boolean conversion with `n + 1` shares has two elements.
* `Masking.PINILimits.exists_isPINI_a2b_not_dvd`: the candidate `(2 ^ (k - 1)) ^ t ∣ |R|` fails for
  three shares of three bits and the order one.
-/

@[expose] public section

namespace Masking

namespace PINILimits

variable {n k : ℕ}

/-! ### Facts on bits -/

/-- The AND with a fixed word commutes with the XOR of a tuple. -/
theorem xorSum_and (T : BitVec k) (f : Fin n → BitVec k) :
    xorSum (fun l => T &&& f l) = T &&& xorSum f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ f, ih]
    ext i hi
    simp [Bool.and_xor_distrib_left]

private theorem decide_xor_decide (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (h : r ↔ (p ∧ ¬q) ∨ (¬p ∧ q)) : (decide p ^^ decide q) = decide r := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- The word with the bits `1, …, n` (below the width `k`). -/
def bitsFromOne (n k : ℕ) : BitVec k := xorSum fun l : Fin n => BitVec.twoPow k (l.val + 1)

/-- Bit `i` is set exactly when `1 ≤ i ≤ n` and `i < k`. -/
theorem getLsbD_bitsFromOne (n k i : ℕ) :
    (bitsFromOne n k).getLsbD i = decide (1 ≤ i ∧ i ≤ n ∧ i < k) := by
  unfold bitsFromOne
  induction n with
  | zero =>
    simp
    omega
  | succ n ih =>
    rw [xorSum_castSucc, BitVec.getLsbD_xor]
    simp only [Fin.val_castSucc, Fin.val_last, BitVec.getLsbD_twoPow]
    rw [ih, ← Bool.decide_and]
    exact decide_xor_decide _ _ _ (by omega)

/-- The bit `j` of `E`, after a change of all bits if `ρ` is one, as a word. -/
theorem xor_allOnes_and_twoPow (E : BitVec k) (ρ : Bool) (j : ℕ) :
    (E ^^^ (if ρ then BitVec.allOnes k else 0)) &&& BitVec.twoPow k j =
      if (E.getLsbD j ^^ ρ) then BitVec.twoPow k j else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
  by_cases hji : j = i
  · subst hji
    cases ρ <;> cases h : E.getLsbD j <;> simp [hi]
  · have hd : decide (j = i) = false := by simp [hji]
    have hz (b : Bool) : (if b then BitVec.twoPow k j else 0).getLsbD i = false := by
      cases b <;> simp [BitVec.getLsbD_twoPow, hji]
    rw [hd, hz]
    simp

/-! ### The conversion -/

/-- The mask of the output share `l + 1`: the bit `l + 1` of `E ⊕ (ρ, …, ρ)`, at its position. -/
def oneBitMask (y : Fin (n + 1) → BitVec k) (ρ : Bool) (l : Fin n) : BitVec k :=
  ((wordSum (n + 1) k y ^^^ xorSum y) ^^^ (if ρ then BitVec.allOnes k else 0)) &&&
    BitVec.twoPow k (l.val + 1)

/-- The arithmetic to Boolean conversion with `n + 1` shares and one random bit. See the module
documentation. The only wires are the output shares. -/
def oneBitA2B (n k : ℕ) : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) Bool (Fin (n + 1)) where
  wire j x ρ :=
    Fin.cases
      (wordSum (n + 1) k (x 0) ^^^ xorSum fun l : Fin n => x 0 l.succ ^^^ oneBitMask (x 0) ρ l)
      (fun l => x 0 l.succ ^^^ oneBitMask (x 0) ρ l) j
  out _ j := j

/-- Correctness: the conversion keeps the secret, for each number of shares and each width. -/
theorem oneBitA2B_implements (n k : ℕ) :
    Implements (oneBitA2B n k) (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k)
      fun s => s := by
  intro x ρ l
  rw [Subsingleton.elim l 0]
  change xorSum (fun j => (oneBitA2B n k).wire j x ρ) = wordSum (n + 1) k (x 0)
  rw [xorSum_succ]
  simp only [oneBitA2B, Fin.cases_zero, Fin.cases_succ]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The output share `l + 1` is the input share `l + 1` with one bit changed or not changed. -/
theorem oneBitA2B_wire_succ (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Bool) (l : Fin n) :
    (oneBitA2B n k).wire l.succ x ρ =
      x 0 l.succ ^^^
        if ((wordSum (n + 1) k (x 0) ^^^ xorSum (x 0)).getLsbD (l.val + 1) ^^ ρ) then
          BitVec.twoPow k (l.val + 1) else 0 := by
  simp only [oneBitA2B, Fin.cases_succ, oneBitMask, xor_allOnes_and_twoPow]

private theorem bool_high (w y s r : Bool) :
    (w ^^ ((y ^^ s) ^^ (((w ^^ s) ^^ r) && true))) = (y ^^ (r && true)) := by
  cases w <;> cases y <;> cases s <;> cases r <;> rfl

private theorem bool_low (w y r : Bool) :
    (w ^^ ((y ^^ w) ^^ (((w ^^ w) ^^ r) && false))) = (y ^^ (r && false)) := by
  cases w <;> cases y <;> cases r <;> rfl

/-- With `k` or more shares, the output share `0` is the input share `0` with all bits `1, …, k - 1`
changed or not changed. -/
theorem oneBitA2B_wire_zero (hk : k ≤ n + 1) (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Bool) :
    (oneBitA2B n k).wire 0 x ρ = x 0 0 ^^^ if ρ then bitsFromOne n k else 0 := by
  have hX : xorSum (fun l : Fin n => x 0 l.succ) = x 0 0 ^^^ xorSum (x 0) := by
    rw [xorSum_succ (x 0), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  change wordSum (n + 1) k (x 0) ^^^ xorSum (fun l : Fin n => x 0 l.succ ^^^ oneBitMask (x 0) ρ l) = _
  rw [xorSum_xor, hX]
  unfold oneBitMask
  rw [xorSum_and]
  change _ ^^^ (_ ^^^ (_ &&& bitsFromOne n k)) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hI : (if ρ then BitVec.allOnes k else 0).getLsbD i = ρ := by
    cases ρ <;> simp [hi]
  have hI' : (if ρ then bitsFromOne n k else 0).getLsbD i = (ρ && (bitsFromOne n k).getLsbD i) := by
    cases ρ <;> simp
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hI, hI', getLsbD_bitsFromOne]
  by_cases h1 : 1 ≤ i
  · rw [show decide (1 ≤ i ∧ i ≤ n ∧ i < k) = true from decide_eq_true ⟨h1, by omega, hi⟩]
    exact bool_high _ _ _ _
  · obtain rfl : i = 0 := by omega
    have hp : (xorSum (x 0)).getLsbD 0 = (wordSum (n + 1) k (x 0)).getLsbD 0 :=
      par_xorSum_eq_par_sum (x 0)
    rw [show decide (1 ≤ 0 ∧ 0 ≤ n ∧ 0 < k) = false from decide_eq_false (by omega), hp]
    exact bool_low _ _ _

private def xorPerm (b : Bool) : Bool ≃ Bool where
  toFun r := r ^^ b
  invFun r := r ^^ b
  left_inv r := by cases r <;> cases b <;> rfl
  right_inv r := by cases r <;> cases b <;> rfl

/-- With `k` or more shares, the distribution of each output share depends only on the input share
with the same index. -/
theorem oneBitA2B_simulatable (hk : k ≤ n + 1) (j : Fin (n + 1)) :
    Simulatable ((oneBitA2B n k).wire j) fun _ => {j} := by
  intro x x' hx
  revert hx
  refine Fin.cases (fun hx => ?_) (fun l hx => ?_) j
  · have he : (oneBitA2B n k).wire 0 x = (oneBitA2B n k).wire 0 x' := by
      funext ρ
      rw [oneBitA2B_wire_zero hk, oneBitA2B_wire_zero hk, hx 0 0 (Finset.mem_singleton_self _)]
    rw [he]
  · let c := (wordSum (n + 1) k (x 0) ^^^ xorSum (x 0)).getLsbD (l.val + 1)
    let c' := (wordSum (n + 1) k (x' 0) ^^^ xorSum (x' 0)).getLsbD (l.val + 1)
    refine sameDist_of_equiv (xorPerm (c ^^ c')) fun ρ => ?_
    change (oneBitA2B n k).wire l.succ x' (ρ ^^ (c ^^ c')) = (oneBitA2B n k).wire l.succ x ρ
    rw [oneBitA2B_wire_succ, oneBitA2B_wire_succ, hx 0 l.succ (Finset.mem_singleton_self _)]
    have hb : (c' ^^ (ρ ^^ (c ^^ c'))) = (c ^^ ρ) := by
      cases c <;> cases c' <;> cases ρ <;> rfl
    change _ ^^^ (if (c' ^^ (ρ ^^ (c ^^ c'))) then _ else _) = _ ^^^ (if (c ^^ ρ) then _ else _)
    rw [hb]

/-- With `k` or more shares of `k` bits, the conversion with one random bit is 1-PINI. -/
theorem oneBitA2B_isPINI (hk : k ≤ n + 1) : IsPINI (oneBitA2B n k) 1 :=
  isPINI_one_of_wire _
    (fun w => ⟨{w}, by simp, oneBitA2B_simulatable hk w⟩) (fun j => oneBitA2B_simulatable hk j)

/-- For `2 ≤ k ≤ n + 1`, the least size of the random space of a correct arithmetic to Boolean
conversion with `n + 1` shares of `k` bits that is 1-PINI is 2. The size does not depend on the
width. -/
theorem isLeast_card_isPINI_one_a2b (n k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n + 1) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W),
        Implements G (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k) (fun s => s) ∧
          IsPINI G 1 ∧ Fintype.card R = c}
      2 := by
  constructor
  · exact ⟨Bool, Fin (n + 1), inferInstance, inferInstance, inferInstance, oneBitA2B n k,
      oneBitA2B_implements n k, oneBitA2B_isPINI hk, Fintype.card_bool⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos
      (two_dvd_card_of_isPINI_a2b (by omega) hk2 le_rfl hG h)

/-- The candidate bound `(2 ^ (k - 1)) ^ t ∣ |R|` for a `t`-PINI conversion with `t < n - 1` is false
for the arithmetic to Boolean direction. For three shares of three bits and the order one, the
candidate says that 4 divides the number of the random values. A correct 1-PINI conversion with two
random values exists. -/
theorem exists_isPINI_a2b_not_dvd :
    ∃ G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec 3) Bool (Fin 3),
      Implements G (addEncoding 3 (BitVec 3)) (xorEncoding 3 3) (fun s => s) ∧ IsPINI G 1 ∧
        ¬ (2 ^ (3 - 1)) ^ 1 ∣ Fintype.card Bool :=
  ⟨oneBitA2B 2 3, oneBitA2B_implements 2 3, oneBitA2B_isPINI le_rfl, by decide⟩

end PINILimits

end Masking
