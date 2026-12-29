/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Security.Folklore.Order
public import Masking.Security.MixedPINI.OneRand
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Abel

/-!
# PINI conversions with a small random space

The file `Masking.Explore.PINILimits.RandomSpace` proves: a correct conversion with `n + 1` shares of
`k` bits that is `n`-PINI has a multiple of `(2 ^ (k - 1)) ^ n` random values. This file gives
conversions with exactly `(2 ^ (k - 1)) ^ n` random values, for the two directions, each `n`, and each
`k`. Thus the bound is exact. The file also gives a `t`-PINI conversion with `(2 ^ (k - 1)) ^ t` random
values for each order `t ≤ n`.

## The conversions

The random values are `t` even words `ρ₁, …, ρₜ`. A word is even if its lowest bit is zero.

* Boolean to arithmetic: the output share `j` is `xⱼ + ρⱼ` for `1 ≤ j ≤ t`, and `xⱼ` for `t < j ≤ n`.
  The output share `0` is the secret minus the sum of the other output shares.
* Arithmetic to Boolean: the output share `j` is `xⱼ ⊕ ρⱼ` for `1 ≤ j ≤ t`, and `xⱼ` for `t < j ≤ n`.
  The output share `0` is the secret XOR the other output shares.

The lowest bit of the output share `j` is the lowest bit of the input share `j`, for `1 ≤ j`. A PINI
simulator has the input share `j`. Thus this bit needs no mask.

These are gadgets (`Masking.Gadget`), not circuits. Their only wires are the `n + 1` output shares.
A circuit has more wires. The file `Masking.Explore.PINILimits.Internal` shows that more wires cannot
give a smaller random space.

## Main definitions

* `Masking.PINILimits.maskGadget`: the general form, for an additive output encoding, a set of masks,
  and the indices of the shares that get a mask.
* `Masking.PINILimits.evenMaskB2A`, `Masking.PINILimits.evenMaskA2B`: the conversions with `n` masks.
* `Masking.PINILimits.evenMaskB2AAt`, `Masking.PINILimits.evenMaskA2BAt`: the conversions with `t ≤ n`
  masks.

## Main statements

* `Masking.PINILimits.evenMaskB2A_implements`, `Masking.PINILimits.evenMaskB2A_isPINI`,
  `Masking.PINILimits.card_evenWords`, and the same for the other conversions.
* `Masking.PINILimits.isLeast_card_isPINI_b2a`, `Masking.PINILimits.isLeast_card_isPINI_a2b`: the
  least random space of an `n`-PINI conversion with `n + 1` shares has `(2 ^ (k - 1)) ^ n` elements.
* `Masking.PINILimits.isLeast_card_isPINI_one_b2a`: the least random space of a 1-PINI Boolean to
  arithmetic conversion with `n + 1` shares, `1 ≤ n`, has `2 ^ (k - 1)` elements.
* `Masking.PINILimits.isLeast_card_isSNI_b2a_two`, `Masking.PINILimits.isLeast_card_isSNI_a2b_two`:
  the least random space of a 1-SNI conversion with two shares has `2 ^ k` elements.
* `Masking.PINILimits.two_mul_min_isPINI_eq_min_isSNI_two`: for one or more bits, the PINI minimum for
  two shares is half of the SNI minimum.
-/

@[expose] public section

namespace Masking

namespace PINILimits

/-! ### The general form -/

section General

variable {V M J : Type*} [AddCommGroup V] [Fintype J] {n : ℕ}

/-- A conversion gadget with `n + 1` shares for the additive output encoding. The decoder of the input
encoding is `D`. The random values are masks in `M` with the indices in `J`, and `val` gives the word of
a mask. The mask `i` goes to the share `emb i + 1`. The output share `l + 1` is the input share `l + 1`
plus its masks. The output share `0` is the secret minus the sum of the other output shares. The only
wires are the output shares. -/
def maskGadget (n : ℕ) (D : (Fin (n + 1) → V) → V) (val : M → V) (emb : J → Fin n) :
    Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) V (J → M) (Fin (n + 1)) where
  wire j x ρ :=
    Fin.cases
      (D (x 0) - ∑ l : Fin n, (x 0 l.succ + ∑ i, if emb i = l then val (ρ i) else 0))
      (fun l => x 0 l.succ + ∑ i, if emb i = l then val (ρ i) else 0) j
  out _ j := j

variable (D : (Fin (n + 1) → V) → V) (val : M → V) (emb : J → Fin n)

/-- The gadget is correct for each decoder `D` and each set of masks. -/
theorem maskGadget_implements :
    Implements (maskGadget n D val emb) ⟨D⟩ (addEncoding (n + 1) V) fun s => s := by
  intro x ρ l
  rw [Subsingleton.elim l 0]
  change ∑ j, (maskGadget n D val emb).wire j x ρ = D (x 0)
  rw [Fin.sum_univ_succ]
  simp [maskGadget]

/-- With one mask for each share `1, …, n`, the output share `l + 1` is `x (l + 1) + val (ρ l)`. -/
theorem maskGadget_wire_succ_id (x : Fin 1 → Fin (n + 1) → V) (ρ : Fin n → M) (l : Fin n) :
    (maskGadget n D val id).wire l.succ x ρ = x 0 l.succ + val (ρ l) := by
  change x 0 l.succ + ∑ i, (if id i = l then val (ρ i) else 0) = _
  simp

/-- With one mask for each share `1, …, n`, the output share `0` is the secret minus the other output
shares. -/
theorem maskGadget_wire_zero_id (x : Fin 1 → Fin (n + 1) → V) (ρ : Fin n → M) :
    (maskGadget n D val id).wire 0 x ρ = D (x 0) - ∑ l : Fin n, (x 0 l.succ + val (ρ l)) := by
  change D (x 0) - ∑ l : Fin n, (x 0 l.succ + ∑ i, if id i = l then val (ρ i) else 0) = _
  simp

variable [DecidableEq J] [Fintype M] [DecidableEq V]

/-- Let the masks permit the translation by `D y - ∑ j, y j` for each `y`, and let different masks go
to different shares. Then each set `Q` of wires of the gadget with at most as many elements as the
number of the masks is simulatable from the input shares with the indices in `Q`. -/
theorem maskGadget_simulatable (hemb : Function.Injective emb) (shift : (Fin (n + 1) → V) → M ≃ M)
    (hshift : ∀ y m, val (shift y m) = val m + (D y - ∑ j, y j)) (Q : Finset (Fin (n + 1)))
    (hQ : Q.card ≤ Fintype.card J) :
    Simulatable ((maskGadget n D val emb).obs Q) fun _ => Q := by
  intro x x' hx
  by_cases h0 : (0 : Fin (n + 1)) ∈ Q
  · obtain ⟨j₀, hj₀⟩ : ∃ j, (emb j).succ ∉ Q := by
      by_contra hall
      have hall' : ∀ j, (emb j).succ ∈ Q := fun j => by
        by_contra hj
        exact hall ⟨j, hj⟩
      have hsub : (Finset.univ.image fun j => (emb j).succ) ⊆ Q.erase 0 := by
        intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, hall' j⟩
      have hc := Finset.card_le_card hsub
      have hinj : Function.Injective fun j => (emb j).succ :=
        fun a b hab => hemb (Fin.succ_injective n hab)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Finset.card_erase_of_mem h0] at hc
      have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    let e (y : Fin (n + 1) → V) : (J → M) ≃ (J → M) :=
      Equiv.piCongrRight fun i => if i = j₀ then shift y else Equiv.refl M
    have he (y : Fin (n + 1) → V) (ρ : J → M) (i : J) :
        val (e y ρ i) = val (ρ i) + if i = j₀ then D y - ∑ j, y j else 0 := by
      by_cases hi : i = j₀ <;> simp [e, hi, hshift]
    have hsum (ρ : J → M) :
        ∑ l : Fin n, ∑ i, (if emb i = l then val (ρ i) else 0) = ∑ i, val (ρ i) := by
      rw [Finset.sum_comm]
      simp
    let g (y : Fin (n + 1) → V) (ρ : J → M) (w : Q) : V :=
      Fin.cases (y 0 - ∑ i, val (ρ i))
        (fun l => y l.succ + ∑ i, if emb i = l then val (ρ i) else 0) w.1
    have hg (y : Fin 1 → Fin (n + 1) → V) (ρ : J → M) :
        (maskGadget n D val emb).obs Q y (e (y 0) ρ) = g (y 0) ρ := by
      funext w
      obtain ⟨w, hw⟩ := w
      revert hw
      refine Fin.cases (fun _ => ?_) (fun l hw => ?_) w
      · change D (y 0) - ∑ l : Fin n,
          (y 0 l.succ + ∑ i, if emb i = l then val (e (y 0) ρ i) else 0) = y 0 0 - ∑ i, val (ρ i)
        rw [Finset.sum_add_distrib, hsum]
        simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Fin.sum_univ_succ]
        abel
      · change y 0 l.succ + ∑ i, (if emb i = l then val (e (y 0) ρ i) else 0) =
          y 0 l.succ + ∑ i, if emb i = l then val (ρ i) else 0
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : emb i = l
        · have hne : i ≠ j₀ := fun h => hj₀ (by rw [← h, hi]; exact hw)
          simp [hi, he, hne]
        · simp [hi]
    have hgg : g (x 0) = g (x' 0) := by
      funext ρ w
      obtain ⟨w, hw⟩ := w
      revert hw
      refine Fin.cases (fun hw => ?_) (fun l hw => ?_) w
      · change x 0 0 - _ = x' 0 0 - _
        rw [hx 0 0 hw]
      · change x 0 l.succ + _ = x' 0 l.succ + _
        rw [hx 0 l.succ hw]
    refine sameDist_of_equiv ((e (x 0)).symm.trans (e (x' 0))) fun r => ?_
    change (maskGadget n D val emb).obs Q x' (e (x' 0) ((e (x 0)).symm r)) = _
    rw [hg x', ← hgg, ← hg x, Equiv.apply_symm_apply]
  · have hobs : (maskGadget n D val emb).obs Q x = (maskGadget n D val emb).obs Q x' := by
      funext r w
      obtain ⟨w, hw⟩ := w
      revert hw
      refine Fin.cases (fun hw => absurd hw h0) (fun l hw => ?_) w
      change x 0 l.succ + _ = x' 0 l.succ + _
      rw [hx 0 l.succ hw]
    rw [hobs]

/-- Let the masks permit the translation by `D y - ∑ j, y j` for each `y`, and let different masks go
to different shares. Then the gadget is `t`-PINI, if `t` is at most the number of the masks. -/
theorem maskGadget_isPINI (hemb : Function.Injective emb) (shift : (Fin (n + 1) → V) → M ≃ M)
    (hshift : ∀ y m, val (shift y m) = val m + (D y - ∑ j, y j)) {t : ℕ}
    (ht : t ≤ Fintype.card J) : IsPINI (maskGadget n D val emb) t := by
  intro P A hPA
  refine ⟨P, le_rfl, ?_⟩
  have hout : (maskGadget n D val emb).outWiresAt A = A := by
    ext w
    simp [Gadget.outWiresAt, Gadget.outWires, maskGadget]
  rw [hout, Finset.union_comm A P]
  exact maskGadget_simulatable D val emb hemb shift hshift _
    ((Finset.card_union_le _ _).trans (hPA.trans ht))

end General

/-! ### The even words -/

variable {n k : ℕ}

/-- The words with the lowest bit zero. There are `2 ^ (k - 1)` such words
(`Masking.PINILimits.card_even`). -/
abbrev EvenWord (k : ℕ) : Type := {w : BitVec k // par w = false}

/-- Zero belongs to the set of even masks at every width. -/
instance : Nonempty (EvenWord k) := ⟨⟨0, par_zero⟩⟩

/-- The XOR of a tuple and the sum of the tuple have the same lowest bit. -/
theorem par_xorSum_eq_par_sum (y : Fin n → BitVec k) : par (xorSum y) = par (∑ j, y j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorSum_succ, Fin.sum_univ_succ, par_xor, par_add, ih]

/-- The addition of an even word is a permutation of the even words. -/
def EvenWord.addRight (d : BitVec k) (hd : par d = false) : EvenWord k ≃ EvenWord k where
  toFun m := ⟨m.1 + d, by rw [par_add, m.2, hd]; rfl⟩
  invFun m := ⟨m.1 - d, by rw [par_sub, m.2, hd]; rfl⟩
  left_inv m := Subtype.ext (by simp)
  right_inv m := Subtype.ext (by simp)

/-- The XOR with an even word is a permutation of the even words. -/
def EvenWord.xorRight (d : BitVec k) (hd : par d = false) : EvenWord k ≃ EvenWord k where
  toFun m := ⟨m.1 ^^^ d, by rw [par_xor, m.2, hd]; rfl⟩
  invFun m := ⟨m.1 ^^^ d, by rw [par_xor, m.2, hd]; rfl⟩
  left_inv m := Subtype.ext (by simp [BitVec.xor_assoc])
  right_inv m := Subtype.ext (by simp [BitVec.xor_assoc])

/-- The number of the tuples of `n` even words. -/
theorem card_evenWords (n k : ℕ) : Fintype.card (Fin n → EvenWord k) = (2 ^ (k - 1)) ^ n := by
  rw [Fintype.card_fun, card_even, Fintype.card_fin]

/-- The translation that the Boolean to arithmetic conversion needs is even. -/
theorem par_xorSum_sub_sum (y : Fin n → BitVec k) : par (xorSum y - ∑ j, y j) = false := by
  rw [par_sub, par_xorSum_eq_par_sum]
  simp

/-! ### Boolean to arithmetic -/

/-- The Boolean to arithmetic conversion with `n + 1` shares and `t ≤ n` even words as the random
values. The arithmetic output share `j` is `xⱼ + ρⱼ` for `1 ≤ j ≤ t` and `xⱼ` for `t < j`. The output
share `0` is the secret minus the sum of the other output shares. The only wires are the output
shares. -/
def evenMaskB2AAt {t n : ℕ} (h : t ≤ n) (k : ℕ) :
    Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) (Fin t → EvenWord k) (Fin (n + 1)) :=
  maskGadget n xorSum Subtype.val (Fin.castLE h)

/-- Correctness: the conversion keeps the secret. -/
theorem evenMaskB2AAt_implements {t n : ℕ} (h : t ≤ n) (k : ℕ) :
    Implements (evenMaskB2AAt h k) (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k))
      fun s => s :=
  maskGadget_implements xorSum Subtype.val (Fin.castLE h)

/-- The conversion with `t` even words is `t`-PINI. -/
theorem evenMaskB2AAt_isPINI {t n : ℕ} (h : t ≤ n) (k : ℕ) : IsPINI (evenMaskB2AAt h k) t :=
  maskGadget_isPINI xorSum Subtype.val (Fin.castLE h) (Fin.castLE_injective h)
    (fun y => EvenWord.addRight (xorSum y - ∑ j, y j) (par_xorSum_sub_sum y)) (fun _ _ => rfl)
    (by simp)

/-- The Boolean to arithmetic conversion with `n + 1` shares and `n` even words as the random values.
The arithmetic output share `j` is `xⱼ + ρⱼ` for `1 ≤ j`. The output share `0` is
`(x₀ ⊕ … ⊕ xₙ) - ∑ⱼ (xⱼ + ρⱼ)`. The only wires are the output shares. -/
def evenMaskB2A (n k : ℕ) :
    Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) (Fin n → EvenWord k) (Fin (n + 1)) :=
  maskGadget n xorSum Subtype.val id

/-- Correctness: the conversion keeps the secret. -/
theorem evenMaskB2A_implements (n k : ℕ) :
    Implements (evenMaskB2A n k) (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k))
      fun s => s :=
  maskGadget_implements xorSum Subtype.val id

/-- The conversion is PINI for each order, each number of shares, and each width. -/
theorem evenMaskB2A_isPINI (n k t : ℕ) : IsPINI (evenMaskB2A n k) t :=
  IsPINI.of_pred (maskGadget_isPINI xorSum Subtype.val id Function.injective_id
    (fun y => EvenWord.addRight (xorSum y - ∑ j, y j) (par_xorSum_sub_sum y)) (fun _ _ => rfl)
    (by simp)) t

/-- The output share `l + 1` is `x (l + 1) + ρ l`. -/
theorem evenMaskB2A_output_succ (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Fin n → EvenWord k)
    (l : Fin n) : (evenMaskB2A n k).output x ρ 0 l.succ = x 0 l.succ + (ρ l).1 :=
  maskGadget_wire_succ_id xorSum Subtype.val x ρ l

/-- The output share `l + 1` has the lowest bit of the input share `l + 1`. Thus the conversion does
not mask this bit. -/
theorem evenMaskB2A_par_output (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Fin n → EvenWord k)
    (l : Fin n) : par ((evenMaskB2A n k).output x ρ 0 l.succ) = par (x 0 l.succ) := by
  rw [evenMaskB2A_output_succ, par_add, (ρ l).2]
  simp

/-! ### Arithmetic to Boolean -/

/-- The sum of a tuple of words modulo `2 ^ k`. This is the decoder of arithmetic masking. The
definition fixes the addition of `BitVec k` in a context that uses the group `XorWord k`. -/
def wordSum (n k : ℕ) (y : Fin n → BitVec k) : BitVec k := ∑ j, y j

/-- The translation that the arithmetic to Boolean conversion needs is even. -/
theorem par_wordSum_xor_xorSum (y : Fin n → BitVec k) : par (wordSum n k y ^^^ xorSum y) = false := by
  rw [par_xor, par_xorSum_eq_par_sum]
  simp [wordSum]

/-- The arithmetic to Boolean conversion with `n + 1` shares and `t ≤ n` even words as the random
values. The Boolean output share `j` is `xⱼ ⊕ ρⱼ` for `1 ≤ j ≤ t` and `xⱼ` for `t < j`. The output
share `0` is the secret XOR the other output shares. The definition uses the group `XorWord k`, where
the addition is the XOR. The only wires are the output shares. -/
def evenMaskA2BAt {t n : ℕ} (h : t ≤ n) (k : ℕ) :
    Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) (Fin t → EvenWord k) (Fin (n + 1)) :=
  maskGadget (V := XorWord k) (M := EvenWord k) n (wordSum (n + 1) k) Subtype.val (Fin.castLE h)

/-- Correctness: the conversion keeps the secret. -/
theorem evenMaskA2BAt_implements {t n : ℕ} (h : t ≤ n) (k : ℕ) :
    Implements (evenMaskA2BAt h k) (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k)
      fun s => s := by
  rw [xorEncoding_eq_addEncoding]
  exact maskGadget_implements (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k) Subtype.val
    (Fin.castLE h)

/-- The conversion with `t` even words is `t`-PINI. -/
theorem evenMaskA2BAt_isPINI {t n : ℕ} (h : t ≤ n) (k : ℕ) : IsPINI (evenMaskA2BAt h k) t := by
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  refine maskGadget_isPINI (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k) Subtype.val
    (Fin.castLE h) (Fin.castLE_injective h)
    (fun (y : Fin (n + 1) → BitVec k) =>
      EvenWord.xorRight (wordSum (n + 1) k y ^^^ xorSum y) (par_wordSum_xor_xorSum y))
    (fun (y : Fin (n + 1) → BitVec k) m => ?_) (by simp)
  exact congrArg (fun z => m.1 ^^^ (wordSum (n + 1) k y ^^^ z)) (xorSum_eq_sum y)

/-- The arithmetic to Boolean conversion with `n + 1` shares and `n` even words as the random values.
The Boolean output share `j` is `xⱼ ⊕ ρⱼ` for `1 ≤ j ≤ n`. The output share `0` is the XOR of
`x₀ + … + xₙ` and of the other output shares (`Masking.PINILimits.evenMaskA2B_output_succ`,
`Masking.PINILimits.evenMaskA2B_output_zero`). The definition uses the group `XorWord k`, where the
addition is the XOR. The only wires are the output shares. -/
def evenMaskA2B (n k : ℕ) :
    Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) (Fin n → EvenWord k) (Fin (n + 1)) :=
  maskGadget (V := XorWord k) (M := EvenWord k) n (wordSum (n + 1) k) Subtype.val id

/-- The output share `l + 1` is `x (l + 1) ⊕ ρ l`. -/
theorem evenMaskA2B_output_succ (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Fin n → EvenWord k)
    (l : Fin n) : (evenMaskA2B n k).output x ρ 0 l.succ = x 0 l.succ ^^^ (ρ l).1 :=
  maskGadget_wire_succ_id (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k) Subtype.val x ρ l

/-- The output share `0` is the XOR of the secret and of the other output shares. -/
theorem evenMaskA2B_output_zero (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Fin n → EvenWord k) :
    (evenMaskA2B n k).output x ρ 0 0 =
      (∑ j, x 0 j) ^^^ xorSum fun l : Fin n => x 0 l.succ ^^^ (ρ l).1 := by
  rw [xorSum_eq_sum]
  exact maskGadget_wire_zero_id (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k)
    Subtype.val x ρ

/-- Correctness: the conversion keeps the secret. -/
theorem evenMaskA2B_implements (n k : ℕ) :
    Implements (evenMaskA2B n k) (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k)
      fun s => s := by
  rw [xorEncoding_eq_addEncoding]
  exact maskGadget_implements (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k) Subtype.val id

/-- The conversion is PINI for each order, each number of shares, and each width. -/
theorem evenMaskA2B_isPINI (n k t : ℕ) : IsPINI (evenMaskA2B n k) t := by
  apply IsPINI.of_pred
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  refine maskGadget_isPINI (V := XorWord k) (M := EvenWord k) (wordSum (n + 1) k) Subtype.val id
    Function.injective_id
    (fun (y : Fin (n + 1) → BitVec k) =>
      EvenWord.xorRight (wordSum (n + 1) k y ^^^ xorSum y) (par_wordSum_xor_xorSum y))
    (fun (y : Fin (n + 1) → BitVec k) m => ?_) (by simp)
  exact congrArg (fun z => m.1 ^^^ (wordSum (n + 1) k y ^^^ z)) (xorSum_eq_sum y)

/-! ### The exact minimum -/

/-- The least size of the random space of a correct Boolean to arithmetic conversion with `n + 1`
shares of `k` bits that is `n`-PINI is `(2 ^ (k - 1)) ^ n`. The random space is finite and not empty.
The gadget can have each type of wires. -/
theorem isLeast_card_isPINI_b2a (n k : ℕ) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W),
        Implements G (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k)) (fun s => s) ∧
          IsPINI G n ∧ Fintype.card R = c}
      ((2 ^ (k - 1)) ^ n) := by
  constructor
  · exact ⟨Fin n → EvenWord k, Fin (n + 1), inferInstance, inferInstance, inferInstance,
      evenMaskB2A n k, evenMaskB2A_implements n k, evenMaskB2A_isPINI n k n, card_evenWords n k⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos (two_pow_pred_pow_dvd_card_of_isPINI_b2a hG h)

/-- The least size of the random space of a correct arithmetic to Boolean conversion with `n + 1`
shares of `k` bits that is `n`-PINI is `(2 ^ (k - 1)) ^ n`. -/
theorem isLeast_card_isPINI_a2b (n k : ℕ) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W),
        Implements G (addEncoding (n + 1) (BitVec k)) (xorEncoding (n + 1) k) (fun s => s) ∧
          IsPINI G n ∧ Fintype.card R = c}
      ((2 ^ (k - 1)) ^ n) := by
  constructor
  · exact ⟨Fin n → EvenWord k, Fin (n + 1), inferInstance, inferInstance, inferInstance,
      evenMaskA2B n k, evenMaskA2B_implements n k, evenMaskA2B_isPINI n k n, card_evenWords n k⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos (two_pow_pred_pow_dvd_card_of_isPINI_a2b hG h)

/-- The least size of the random space of a correct Boolean to arithmetic conversion with `n + 1`
shares of `k` bits, `1 ≤ n`, that is 1-PINI is `2 ^ (k - 1)`. More shares do not reduce this number.
For the arithmetic to Boolean direction the same statement is false: see
`Masking.PINILimits.oneBitA2B_isPINI`. -/
theorem isLeast_card_isPINI_one_b2a (n k : ℕ) (hn : 1 ≤ n) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W),
        Implements G (xorEncoding (n + 1) k) (addEncoding (n + 1) (BitVec k)) (fun s => s) ∧
          IsPINI G 1 ∧ Fintype.card R = c}
      (2 ^ (k - 1)) := by
  constructor
  · exact ⟨Fin 1 → EvenWord k, Fin (n + 1), inferInstance, inferInstance, inferInstance,
      evenMaskB2AAt hn k, evenMaskB2AAt_implements hn k, evenMaskB2AAt_isPINI hn k,
      (card_evenWords 1 k).trans (Nat.pow_one _)⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos
      (two_pow_pred_dvd_card_of_isPINI_b2a (by omega) le_rfl hG h)

private theorem card_one_word (k : ℕ) : Fintype.card (Fin 1 → BitVec k) = 2 ^ k := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin, Nat.pow_one]

/-- The least size of the random space of a correct Boolean to arithmetic conversion with two shares
of `k` bits that is 1-SNI is `2 ^ k`. The circuit `Masking.goubinB2AOneRand` has this size. -/
theorem isLeast_card_isSNI_b2a_two (k : ℕ) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
          IsSNI G 1 ∧ Fintype.card R = c}
      (2 ^ k) := by
  constructor
  · exact ⟨_, _, inferInstance, inferInstance, inferInstance,
      (goubinB2AOneRand k).toGadget (wordInterp k), goubinB2AOneRand_implements k,
      goubinB2AOneRand_isSNI k, card_one_word k⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos
      (by simpa using MixedPINI.two_pow_dvd_card_of_isSNI_b2a hG h)

/-- The least size of the random space of a correct arithmetic to Boolean conversion with two shares
of `k` bits that is 1-SNI is `2 ^ k`. The circuit `Masking.goubinA2BOneRand` has this size. -/
theorem isLeast_card_isSNI_a2b_two (k : ℕ) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) ∧
          IsSNI G 1 ∧ Fintype.card R = c}
      (2 ^ k) := by
  constructor
  · exact ⟨_, _, inferInstance, inferInstance, inferInstance,
      (goubinA2BOneRand k).toGadget (wordInterp k), goubinA2BOneRand_implements k,
      goubinA2BOneRand_isSNI k, card_one_word k⟩
  · rintro c ⟨R, W, _, _, _, G, hG, h, rfl⟩
    exact Nat.le_of_dvd Fintype.card_pos
      (by simpa using MixedPINI.two_pow_dvd_card_of_isSNI_a2b hG h)

/-- The exact separation for two shares. For one or more bits, the least random space for 1-PINI
(`(2 ^ (k - 1)) ^ 1` values, `Masking.PINILimits.isLeast_card_isPINI_b2a` with `n = 1`) is half of the
least random space for 1-SNI (`2 ^ k` values, `Masking.PINILimits.isLeast_card_isSNI_b2a_two`). The
difference is one random bit, for each width. For the width zero the two minima are 1. -/
theorem two_mul_min_isPINI_eq_min_isSNI_two (k : ℕ) (hk : 1 ≤ k) :
    2 * (2 ^ (k - 1)) ^ 1 = 2 ^ k := by
  rw [Nat.pow_one, ← Nat.pow_succ']
  congr 1
  omega

/-- The exact separation for two shares, for the two minima themselves (Boolean to arithmetic). For
one or more bits, the least random space `a` of a correct 1-PINI conversion and the least random
space `b` of a correct 1-SNI conversion obey `b = 2 * a`. -/
theorem exists_isLeast_isPINI_isSNI_b2a_two (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℕ,
      IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
          IsPINI G 1 ∧ Fintype.card R = c} a ∧
      IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
          IsSNI G 1 ∧ Fintype.card R = c} b ∧
      b = 2 * a :=
  ⟨_, _, isLeast_card_isPINI_b2a 1 k, isLeast_card_isSNI_b2a_two k,
    (two_mul_min_isPINI_eq_min_isSNI_two k hk).symm⟩

/-- The exact separation for two shares, for the two minima themselves (arithmetic to Boolean). For
one or more bits, the least random space `a` of a correct 1-PINI conversion and the least random
space `b` of a correct 1-SNI conversion obey `b = 2 * a`. -/
theorem exists_isLeast_isPINI_isSNI_a2b_two (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℕ,
      IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) ∧
          IsPINI G 1 ∧ Fintype.card R = c} a ∧
      IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
        Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) ∧
          IsSNI G 1 ∧ Fintype.card R = c} b ∧
      b = 2 * a :=
  ⟨_, _, isLeast_card_isPINI_a2b 1 k, isLeast_card_isSNI_a2b_two k,
    (two_mul_min_isPINI_eq_min_isSNI_two k hk).symm⟩

/-! ### The hypotheses of the lower bounds can hold -/

/-- The circuit `Masking.goubinB2AOneRand` obeys the hypotheses of
`Masking.PINILimits.two_pow_pred_pow_dvd_card_of_isPINI_b2a`. Its random space has `2 ^ k` elements,
twice the minimum for `1 ≤ k`. -/
theorem goubinB2AOneRand_two_pow_pred_dvd (k : ℕ) :
    (2 ^ (k - 1)) ^ 1 ∣ Fintype.card (Fin (goubinB2AOneRand k).randCount → BitVec k) :=
  two_pow_pred_pow_dvd_card_of_isPINI_b2a (goubinB2AOneRand_implements k)
    (goubinB2AOneRand_isPINI k 1)

/-- The circuit `Masking.goubinA2BOneRand` obeys the hypotheses of
`Masking.PINILimits.two_pow_pred_pow_dvd_card_of_isPINI_a2b`. -/
theorem goubinA2BOneRand_two_pow_pred_dvd (k : ℕ) :
    (2 ^ (k - 1)) ^ 1 ∣ Fintype.card (Fin (goubinA2BOneRand k).randCount → BitVec k) :=
  two_pow_pred_pow_dvd_card_of_isPINI_a2b (goubinA2BOneRand_implements k)
    (goubinA2BOneRand_isPINI k 1)

end PINILimits

end Masking
