/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Parity
public import Masking.Explore.PINILimits.Structure
public import Masking.Security.Folklore.XorSum
public import Masking.Security.MixedPINI.Conversions
import Mathlib.Tactic.Abel

/-!
# The random space of a PINI conversion

Let `G` be a correct conversion between Boolean masking and arithmetic masking, with `k`-bit words,
in one of the two directions. Let `R` be the random space of `G`.

## The order `n` with `n + 1` shares

Let `G` be `n`-PINI. Fix an input sharing. Then the number of random values that give the output
shares `u` at the indices `1, …, n` depends only on the lowest bits of the entries of `u`
(`Masking.PINILimits.EvenInvariant`). Thus `(2 ^ (k - 1)) ^ n` divides the number of the random
values. An `n`-SNI conversion needs `(2 ^ k) ^ n`
(`Masking.MixedPINI.two_pow_dvd_card_of_isSNI_b2a`). At positive width the difference is one bit
for each of the `n` masks. XOR and addition agree on the lowest bit, and a PINI conversion can leave this
bit of each share without a mask.

The file `Masking.Explore.PINILimits.Tight` has conversions with exactly `(2 ^ (k - 1)) ^ n` random
values. Thus the bound is exact for the order `n` with `n + 1` shares.

## Each order `1 ≤ t` and each number `2 ≤ n` of shares

* Boolean to arithmetic: `2 ^ (k - 1)` divides the number of the random values.
* Arithmetic to Boolean: `2` divides the number of the random values, for `2 ≤ k`. The method of this
  file gives no more. The file `Masking.Explore.PINILimits.OneBit` shows that a larger bound
  is false in general: for three shares of three bits and the order one, two random values are
  sufficient.

For `n` shares, `1 < t < n - 1` and `k ≥ 3`, see the report for B2A bounds.
At width two both minima are `2 ^ t` for `t < n`. At smaller widths one tape suffices.

## Circuits

A circuit over `wordSignature k` with `c` random words has `(2 ^ k) ^ c` random values. The bounds
give `(k - 1) * n ≤ k * c` for the order `n` with `n + 1` shares, thus `n ≤ c` for `n < k`. They give
`1 ≤ c` for each order `1 ≤ t`, each number `2 ≤ n` of shares, and `2 ≤ k`.

## Main statements

* `Masking.PINILimits.evenInvariant_outputs_b2a`, `Masking.PINILimits.evenInvariant_outputs_a2b`
* `Masking.PINILimits.two_pow_pred_pow_dvd_card_of_isPINI_b2a`,
  `Masking.PINILimits.two_pow_pred_pow_dvd_card_of_isPINI_a2b`
* `Masking.PINILimits.two_pow_pred_dvd_card_of_isPINI_b2a`,
  `Masking.PINILimits.two_dvd_card_of_isPINI_a2b`
* `Masking.PINILimits.le_randCount_of_isPINI_b2a`, `Masking.PINILimits.le_randCount_of_isPINI_a2b`
* `Masking.PINILimits.one_le_randCount_of_isPINI_b2a`,
  `Masking.PINILimits.one_le_randCount_of_isPINI_a2b`
-/

@[expose] public section

namespace Masking

namespace PINILimits

open Cslib.Circuits

/-! ### Helper lemmas -/

/-- The sum of a tuple after a change of one entry. -/
theorem sum_update_eq {m : ℕ} {V : Type*} [AddCommGroup V] (a : Fin m → V) (i : Fin m) (c : V) :
    ∑ l, Function.update a i c l = ∑ l, a l + (c - a i) := by
  have h : Function.update a i c = a + Pi.single i (c - a i) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  rw [h]
  simp [Finset.sum_add_distrib]

/-- The subtraction of the group `XorWord k` is the XOR. -/
theorem xorWord_sub {k : ℕ} (a b : XorWord k) : a - b = BitVec.xor a b := rfl

/-- The addition of the group `XorWord k` is the XOR. -/
theorem xorWord_add {k : ℕ} (a b : XorWord k) : a + b = BitVec.xor a b := rfl

/-- In the group `XorWord k`, a multiple of a word is the word or zero. -/
theorem xorWord_nsmul {k : ℕ} (N : ℕ) (v : XorWord k) : N • v = if N % 2 = 1 then v else 0 := by
  have h2 : (2 : ℕ) • v = 0 := by
    rw [two_nsmul]
    exact BitVec.xor_self
  conv_lhs => rw [← Nat.div_add_mod N 2, add_nsmul, mul_nsmul, h2, nsmul_zero, zero_add]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

/-- Boolean masking is arithmetic masking in the group `XorWord k`. -/
theorem xorEncoding_eq_addEncoding (n k : ℕ) :
    xorEncoding n k = (addEncoding n (XorWord k) : Encoding n (BitVec k)) := by
  unfold xorEncoding addEncoding
  congr 1
  funext x
  exact xorSum_eq_sum x

/-- If `N` times the word 2 is zero, then `2 ^ (k - 1)` divides `N`. -/
theorem two_pow_pred_dvd_of_nsmul {k : ℕ} (N : ℕ) (h : N • ((1 : BitVec k) + 1) = 0) :
    2 ^ (k - 1) ∣ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h2 : ((N * 2 : ℕ) : BitVec k) = 0 := by
    rw [nsmul_eq_mul] at h
    rw [Nat.cast_mul, Nat.cast_ofNat, ← one_add_one_eq_two]
    exact h
  have h3 : 2 ^ k ∣ N * 2 := by
    have h' := congrArg BitVec.toNat h2
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat] at h'
    exact Nat.dvd_of_mod_eq_zero h'
  have h4 : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [h4] at h3
  exact Nat.dvd_of_mul_dvd_mul_right (by decide) h3

variable {n k : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

/-! ### The order `n` with `n + 1` shares -/

/-- Let a correct Boolean to arithmetic conversion with `n + 1` shares be `n`-PINI. Fix an input
sharing `x`. The number of random values that give the output shares `u` at the indices `1, …, n`
depends only on the lowest bits of the entries of `u`. Thus the bits `1, …, k - 1` of these `n`
output shares are uniform and independent conditional on any pattern of lowest bits with positive
probability. The lowest bits can be functions of the input. -/
theorem evenInvariant_outputs_b2a {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k)) fun s => s)
    (h : IsPINI G n) (x : Fin 1 → Fin (n + 1) → BitVec k) :
    EvenInvariant fun r (l : Fin n) => G.output x r 0 l.succ := by
  obtain ⟨a, rfl⟩ : ∃ a, x = fun _ => a :=
    ⟨x 0, funext fun l => by rw [Subsingleton.elim l 0]⟩
  apply evenInvariant_of_update
  intro u i c hc
  obtain ⟨w, hw⟩ := exists_add_double_of_par_eq hc.symm
  let s := xorSum a
  let w' := s ^^^ (s + w)
  have key := count_tail_cycle_update hG h le_rfl i a (a i.succ ^^^ w') (a 0 ^^^ w') u
  have hδ : ((xorEncoding (n + 1) k).decode (Function.update a i.succ (a i.succ ^^^ w')) -
      (xorEncoding (n + 1) k).decode a) +
      ((xorEncoding (n + 1) k).decode (Function.update a 0 (a 0 ^^^ w')) -
        (xorEncoding (n + 1) k).decode
          (Function.update (Function.update a i.succ (a i.succ ^^^ w')) 0 (a 0 ^^^ w'))) =
      w + w := by
    change (xorSum _ - xorSum a) + (xorSum _ - xorSum _) = _
    rw [xorSum_update, xorSum_update, xorSum_update, xorSum_update,
      Function.update_of_ne (Fin.succ_ne_zero i).symm]
    have e₁ (b : BitVec k) : b ^^^ (b ^^^ w') = w' := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have e₂ : xorSum a ^^^ w' = s + w := by
      change s ^^^ (s ^^^ (s + w)) = s + w
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have e₃ : s + w ^^^ w' = s := by
      change s + w ^^^ (s ^^^ (s + w)) = s
      rw [BitVec.xor_comm s, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [e₁, e₁, e₂, e₃]
    change s + w - s + (s + w - s) = w + w
    abel
  rw [hδ, ← hw] at key
  exact key.symm

/-- Let a correct arithmetic to Boolean conversion with `n + 1` shares be `n`-PINI. Fix an input
sharing `x`. The number of random values that give the output shares `u` at the indices `1, …, n`
depends only on the lowest bits of the entries of `u`. -/
theorem evenInvariant_outputs_a2b {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k) fun s => s)
    (h : IsPINI G n) (x : Fin 1 → Fin (n + 1) → BitVec k) :
    EvenInvariant fun r (l : Fin n) => G.output x r 0 l.succ := by
  obtain ⟨a, rfl⟩ : ∃ a, x = fun _ => a :=
    ⟨x 0, funext fun l => by rw [Subsingleton.elim l 0]⟩
  apply evenInvariant_of_update
  intro u i c hc
  obtain ⟨w, hw⟩ := exists_xor_double_of_par_eq hc.symm
  let s : BitVec k := ∑ l, a l
  obtain ⟨p, hp⟩ := exists_double_of_par (d := (s ^^^ (w + w)) - s) (by
    rw [par_sub, par_xor, par_double]
    simp)
  rw [xorEncoding_eq_addEncoding] at hG
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  have key := count_tail_cycle_update (V := XorWord k) (G := G) hG h le_rfl i a (a i.succ + p)
    (a 0 + p) u
  have hδ : ((∑ l, Function.update a i.succ (a i.succ + p) l) ^^^ s) ^^^
      ((∑ l, Function.update a 0 (a 0 + p) l) ^^^
        (∑ l, Function.update (Function.update a i.succ (a i.succ + p)) 0 (a 0 + p) l)) =
      w + w := by
    rw [sum_update_eq, sum_update_eq, sum_update_eq,
      Function.update_of_ne (Fin.succ_ne_zero i).symm, sum_update_eq]
    have e₁ (b : BitVec k) : b + p - b = p := by abel
    rw [e₁, e₁]
    change ((s + p) ^^^ s) ^^^ ((s + p) ^^^ (s + p + p)) = w + w
    have e₂ : s + p + p = s ^^^ (w + w) := by
      rw [add_assoc, ← hp]
      abel
    rw [e₂, BitVec.xor_comm (s + p) s, BitVec.xor_assoc, ← BitVec.xor_assoc (s + p),
      BitVec.xor_self, BitVec.zero_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have e : u i ^^^ (((∑ l, Function.update a i.succ (a i.succ + p) l) ^^^ s) ^^^
      ((∑ l, Function.update a 0 (a 0 + p) l) ^^^
        (∑ l, Function.update (Function.update a i.succ (a i.succ + p)) 0 (a 0 + p) l))) = c := by
    rw [hδ, hw]
  refine (key.trans ?_).symm
  exact congrArg (fun v => count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ)
    (Function.update u i v)) e

/-- A correct Boolean to arithmetic conversion with `n + 1` shares of `k` bits that is `n`-PINI: the
number of the random values is a multiple of `(2 ^ (k - 1)) ^ n`. For two shares, `2 ^ (k - 1)` divides
this number. -/
theorem two_pow_pred_pow_dvd_card_of_isPINI_b2a
    {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k)) fun s => s)
    (h : IsPINI G n) : (2 ^ (k - 1)) ^ n ∣ Fintype.card R :=
  (evenInvariant_outputs_b2a hG h fun _ _ => 0).dvd_card

/-- A correct arithmetic to Boolean conversion with `n + 1` shares of `k` bits that is `n`-PINI: the
number of the random values is a multiple of `(2 ^ (k - 1)) ^ n`. For two shares, `2 ^ (k - 1)` divides
this number. -/
theorem two_pow_pred_pow_dvd_card_of_isPINI_a2b
    {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k) fun s => s)
    (h : IsPINI G n) : (2 ^ (k - 1)) ^ n ∣ Fintype.card R :=
  (evenInvariant_outputs_a2b hG h fun _ _ => 0).dvd_card

/-! ### Each order of one or more, and each number of shares -/

/-- A correct Boolean to arithmetic conversion with `n` shares of `k` bits, `2 ≤ n`, that is `t`-PINI
for an order `1 ≤ t`: the number of the random values is a multiple of `2 ^ (k - 1)`. -/
theorem two_pow_pred_dvd_card_of_isPINI_b2a {t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hG : Implements G (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s)
    (h : IsPINI G t) : 2 ^ (k - 1) ∣ Fintype.card R := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have key := card_nsmul_second_difference hG h ht hij (fun _ => 0) 0 1 0 1
  change Fintype.card R • (xorSum _ + xorSum _) = Fintype.card R • (xorSum _ + xorSum _) at key
  have hX (a b : BitVec k) : xorSum (Function.update (Function.update (fun _ : Fin n => 0)
      ⟨0, by omega⟩ a) ⟨1, by omega⟩ b) = a ^^^ b := by
    rw [xorSum_update, xorSum_update_zero, Function.update_of_ne hij.symm, zero_xor_word]
  have e : ((0 : BitVec k) ^^^ 0) + ((1 : BitVec k) ^^^ 1) = 0 := by simp
  have e' : ((1 : BitVec k) ^^^ 0) + ((0 : BitVec k) ^^^ 1) = 1 + 1 := by simp
  rw [hX, hX, hX, hX, e, e', smul_zero] at key
  exact two_pow_pred_dvd_of_nsmul _ key.symm

/-- A correct arithmetic to Boolean conversion with `n` shares of `k` bits, `2 ≤ n` and `2 ≤ k`, that
is `t`-PINI for an order `1 ≤ t`: the number of the random values is even. -/
theorem two_dvd_card_of_isPINI_a2b {t : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hG : Implements G (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s)
    (h : IsPINI G t) : 2 ∣ Fintype.card R := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  rw [xorEncoding_eq_addEncoding] at hG
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  have key := card_nsmul_second_difference (V := XorWord k) (G := G) hG h ht hij
    (fun _ => (0 : BitVec k)) (0 : BitVec k) (1 : BitVec k) (0 : BitVec k) (1 : BitVec k)
  rw [xorWord_nsmul, xorWord_nsmul] at key
  by_contra hodd
  have h1 : Fintype.card R % 2 = 1 := by omega
  simp only [h1, ↓reduceIte] at key
  rw [xorWord_add, xorWord_add] at key
  have key' : (∑ l, Function.update (Function.update (fun _ : Fin n => (0 : BitVec k))
        ⟨0, by omega⟩ 0) ⟨1, by omega⟩ 0 l) ^^^
      (∑ l, Function.update (Function.update (fun _ : Fin n => (0 : BitVec k))
        ⟨0, by omega⟩ 1) ⟨1, by omega⟩ 1 l) =
      (∑ l, Function.update (Function.update (fun _ : Fin n => (0 : BitVec k))
        ⟨0, by omega⟩ 1) ⟨1, by omega⟩ 0 l) ^^^
      (∑ l, Function.update (Function.update (fun _ : Fin n => (0 : BitVec k))
        ⟨0, by omega⟩ 0) ⟨1, by omega⟩ 1 l) := key
  simp only [sum_update_eq, Function.update_of_ne hij.symm, Finset.sum_const_zero, sub_zero,
    add_zero, zero_add, BitVec.xor_self] at key'
  exact word_two_ne_zero hk (by simpa using key')

/-! ### Circuits -/

private theorem card_words (k c : ℕ) : Fintype.card (Fin c → BitVec k) = 2 ^ (k * c) := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin, ← Nat.pow_mul]

private theorem mul_le_of_dvd_words {c : ℕ}
    (h : (2 ^ (k - 1)) ^ n ∣ Fintype.card (Fin c → BitVec k)) : (k - 1) * n ≤ k * c := by
  rw [card_words, ← Nat.pow_mul] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h

private theorem le_of_mul_le {c : ℕ} (hk : n < k) (h : (k - 1) * n ≤ k * c) : n ≤ c := by
  by_contra hc
  have h₁ : (k - 1) * (c + 1) ≤ (k - 1) * n := Nat.mul_le_mul_left _ (by omega)
  have h₂ : (k - 1) * (c + 1) = k * c + k - (c + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- A circuit over `wordSignature k` for the Boolean to arithmetic conversion with `n + 1` shares that
is `n`-PINI has `(k - 1) * n ≤ k * c` for its number `c` of random words. -/
theorem mul_le_randCount_of_isPINI_b2a
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (n + 1) k)
      (addEncoding (n + 1) (BitVec k)) fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) n) :
    (k - 1) * n ≤ k * c.randCount :=
  mul_le_of_dvd_words (two_pow_pred_pow_dvd_card_of_isPINI_b2a hc h)

/-- A circuit over `wordSignature k` for the arithmetic to Boolean conversion with `n + 1` shares that
is `n`-PINI has `(k - 1) * n ≤ k * c` for its number `c` of random words. -/
theorem mul_le_randCount_of_isPINI_a2b
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n + 1) (BitVec k))
      (xorEncoding (n + 1) k) fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) n) :
    (k - 1) * n ≤ k * c.randCount :=
  mul_le_of_dvd_words (two_pow_pred_pow_dvd_card_of_isPINI_a2b hc h)

/-- A circuit over `wordSignature k` for the Boolean to arithmetic conversion with `n + 1` shares that
is `n`-PINI has at least `n` random words, if the word has more than `n` bits. For two shares this is
`Masking.one_le_randCount_of_isPINI_b2a`. -/
theorem le_randCount_of_isPINI_b2a (hk : n < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (n + 1) k)
      (addEncoding (n + 1) (BitVec k)) fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) n) :
    n ≤ c.randCount :=
  le_of_mul_le hk (mul_le_randCount_of_isPINI_b2a c hc h)

/-- A circuit over `wordSignature k` for the arithmetic to Boolean conversion with `n + 1` shares that
is `n`-PINI has at least `n` random words, if the word has more than `n` bits. For two shares this is
`Masking.one_le_randCount_of_isPINI_a2b`. -/
theorem le_randCount_of_isPINI_a2b (hk : n < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n + 1) (BitVec k))
      (xorEncoding (n + 1) k) fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) n) :
    n ≤ c.randCount :=
  le_of_mul_le hk (mul_le_randCount_of_isPINI_a2b c hc h)

/-- A circuit over `wordSignature k` for the Boolean to arithmetic conversion with `n` shares,
`2 ≤ n`, that is `t`-PINI for an order `1 ≤ t` has at least one random word, for two or more bits. -/
theorem one_le_randCount_of_isPINI_b2a {t : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (addEncoding n (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) t) : 1 ≤ c.randCount := by
  have hd := two_pow_pred_dvd_card_of_isPINI_b2a hn ht hc h
  rw [card_words] at hd
  have hle := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd
  by_contra hr
  have h0 : c.randCount = 0 := by omega
  rw [h0] at hle
  omega

/-- A circuit over `wordSignature k` for the arithmetic to Boolean conversion with `n` shares,
`2 ≤ n`, that is `t`-PINI for an order `1 ≤ t` has at least one random word, for two or more bits. -/
theorem one_le_randCount_of_isPINI_a2b {t : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k)) (xorEncoding n k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) t) : 1 ≤ c.randCount := by
  have hd := two_dvd_card_of_isPINI_a2b hn hk ht hc h
  rw [card_words] at hd
  by_contra hr
  have h0 : c.randCount = 0 := by omega
  rw [h0] at hd
  simp at hd

end PINILimits

end Masking
