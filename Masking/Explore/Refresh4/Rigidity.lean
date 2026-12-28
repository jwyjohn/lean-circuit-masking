/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The wires of a refresh gadget with the minimal randomness

This file examines a refresh gadget on bits with these properties:

* it has `m + 1` shares, with `m ≥ 3`;
* it is correct, and it is `m`-strongly non-interfering;
* the number of its random values is at least 1 and at most `2 ^ m`.

The result is that such a gadget has no useful wires. For each fixed input `x`, each wire is a
constant, or it is one output share or the complement of one output share
(`Masking.wire_rigid`). The index of the output share and the complement can depend on `x`.
The statement does not use a gate model.

## The proof

Let `c x r j` be the output share `j`, and let `f x r` be the value of a wire.
The proof uses signs: `sg b` is `-1` for `true` and `1` for `false`. The function `parity x` is the
product of the signs of all bits of `x`.

1. For each input `x`, the output shares take each value with the correct XOR
   (`Masking.MinRefresh.surj`). Thus the random value and the output shares determine each other.
2. Let `E x A` be the sum of `sg (f x r) * ∏ j ∈ A, sg (c x r j)` for all `r`. The correctness gives
   `E x Aᶜ = parity x * E x A` (`Masking.MinRefresh.corr_compl`). For `2 ≤ |A| ≤ m - 1`, strong
   non-interference gives that `E x A` and `E x Aᶜ` depend on one input share each. A change of a
   third input share changes the sign of `parity x` only. Thus both values are zero.
3. The inversion formula gives `2 ^ m * sg (f x r) = E x ∅ + ∑ j, E x {j} * sg (c x r j)`.
4. All coefficients depend on the same input share. Thus the formula gives a value `± 2 ^ m`
   for each choice of `m + 1` independent signs. Then at most one of the `E x {j}` is not zero.
-/

@[expose] public section

namespace Masking

open Finset

/-! ### Signs and parities -/

namespace Rigidity

/-- The sign of a bit. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl

theorem sg_inj {a b : Bool} : sg a = sg b ↔ a = b := by cases a <;> cases b <;> decide

theorem sg_xor (a b : Bool) : sg (a ^^ b) = sg a * sg b := by cases a <;> cases b <;> rfl

/-- The change of one bit of a vector. -/
def flipAt {n : ℕ} (b : Fin n → Bool) (p : Fin n) : Fin n → Bool :=
  Function.update b p (!b p)

theorem flipAt_same {n : ℕ} (b : Fin n → Bool) (p : Fin n) : flipAt b p p = !b p := by
  simp [flipAt]

theorem flipAt_ne {n : ℕ} (b : Fin n → Bool) {p j : Fin n} (h : j ≠ p) : flipAt b p j = b j := by
  simp [flipAt, h]

/-- The sign of the XOR of all bits. -/
def parity {n : ℕ} (b : Fin n → Bool) : ℤ := ∏ j, sg (b j)

theorem parity_mul_self {n : ℕ} (b : Fin n → Bool) : parity b * parity b = 1 := by
  rw [parity, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => sg_mul_self _

theorem parity_ne_zero {n : ℕ} (b : Fin n → Bool) : parity b ≠ 0 := by
  intro h
  have := parity_mul_self b
  rw [h] at this
  exact absurd this (by decide)

theorem parity_flipAt {n : ℕ} (b : Fin n → Bool) (p : Fin n) :
    parity (flipAt b p) = -parity b := by
  rw [parity, parity, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase univ (fun j => sg (b j)) (Finset.mem_univ p), flipAt_same, sg_not,
    neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [flipAt_ne b (Finset.ne_of_mem_erase hj)]

/-- Two vectors with the same parity that agree outside one position are equal. -/
theorem eq_of_parity_eq {n : ℕ} {b b' : Fin n → Bool} (p : Fin n) (h : ∀ j, j ≠ p → b j = b' j)
    (hp : parity b = parity b') : b = b' := by
  by_contra hne
  have e : b = flipAt b' p := by
    funext j
    by_cases hj : j = p
    · subst hj
      rw [flipAt_same]
      have : b j ≠ b' j := fun e => hne (funext fun i => by
        by_cases hi : i = j
        · rw [hi, e]
        · exact h i hi)
      cases hb : b j <;> cases hb' : b' j <;> simp_all
    · rw [flipAt_ne _ hj, h j hj]
  rw [e, parity_flipAt] at hp
  have := parity_ne_zero b'
  omega

/-- The parity is the sign of the secret of the Boolean encoding. -/
theorem sg_boolEncoding {n : ℕ} (b : Fin n → Bool) : sg ((boolEncoding n).decode b) = parity b := by
  have aux : ∀ l : List Bool, sg (l.foldr xor false) = (l.map sg).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, sg_xor, ih, List.map_cons, List.prod_cons]
  rw [boolEncoding, aux, List.map_ofFn, List.prod_ofFn]
  rfl

end Rigidity

open Rigidity

section Core

variable {m : ℕ} {R : Type*} [Fintype R]

/-- The properties of a refresh gadget that the proof uses.
`c x r j` is the output share `j`. The input is `x`, and the random value is `r`. -/
structure MinRefresh (c : (Fin (m + 1) → Bool) → R → Fin (m + 1) → Bool) : Prop where
  /-- Three or more probes are possible. -/
  three : 3 ≤ m
  /-- The gadget keeps the secret. -/
  correct : ∀ x r, parity (c x r) = parity x
  /-- The distribution of each `m` output shares does not depend on the input. -/
  outputs : ∀ A : Finset (Fin (m + 1)), A.card ≤ m → ∀ x x', ∃ e : R ≃ R,
    ∀ r, ∀ j ∈ A, c x' (e r) j = c x r j
  /-- The gadget has at most `2 ^ m` random values. -/
  card : Fintype.card R ≤ 2 ^ m

/-- The property of a wire `f` of a strongly non-interfering gadget: the distribution of the wire
together with `m - 1` output shares depends on one input share only. -/
def OneShare (c : (Fin (m + 1) → Bool) → R → Fin (m + 1) → Bool)
    (f : (Fin (m + 1) → Bool) → R → Bool) : Prop :=
  ∀ A : Finset (Fin (m + 1)), A.card + 1 ≤ m → ∃ i, ∀ x x', x i = x' i → ∃ e : R ≃ R,
    ∀ r, f x' (e r) = f x r ∧ ∀ j ∈ A, c x' (e r) j = c x r j

namespace MinRefresh

variable {c : (Fin (m + 1) → Bool) → R → Fin (m + 1) → Bool} [Nonempty R]

/-- **Step 1.** For each input, the output shares take each value with the correct XOR. -/
theorem surj (h : MinRefresh c) (x b : Fin (m + 1) → Bool) (hb : parity b = parity x) :
    ∃ r, c x r = b := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have move : ∀ p x x' r, ∃ r', ∀ j, j ≠ p → c x' r' j = c x r j := by
    intro p x x' r
    obtain ⟨e, he⟩ := h.outputs (univ.erase p) (by simp) x x'
    exact ⟨e r, fun j hj => he r j (mem_erase.mpr ⟨hj, mem_univ j⟩)⟩
  let b₀ := c x r₀
  have all : ∀ D : Finset (Fin (m + 1)), ∀ x',
      parity x' = parity (fun j => if j ∈ D then !b₀ j else b₀ j) →
      ∃ r, c x' r = fun j => if j ∈ D then !b₀ j else b₀ j := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro x' hx'
      simp only [notMem_empty, ite_false] at hx' ⊢
      obtain ⟨r', hr'⟩ := move 0 x x' r₀
      exact ⟨r', eq_of_parity_eq 0 hr' ((h.correct x' r').trans hx')⟩
    | insert p D hp ih =>
      intro x' hx'
      let b := fun j => if j ∈ D then !b₀ j else b₀ j
      have hflip : (fun j => if j ∈ insert p D then !b₀ j else b₀ j) = flipAt b p := by
        funext j
        by_cases hj : j = p
        · subst hj
          rw [flipAt_same]
          simp [b, hp]
        · rw [flipAt_ne _ hj]
          simp [b, hj]
      rw [hflip] at hx' ⊢
      obtain ⟨r, hr⟩ := ih (flipAt x' 0) (by
        rw [parity_flipAt, hx', parity_flipAt, neg_neg])
      obtain ⟨r', hr'⟩ := move p (flipAt x' 0) x' r
      refine ⟨r', eq_of_parity_eq p (fun j hj => ?_) ((h.correct x' r').trans hx')⟩
      rw [hr' j hj, hr, flipAt_ne _ hj]
  have e : b = fun j => if j ∈ univ.filter (fun j => b j ≠ b₀ j) then !b₀ j else b₀ j := by
    funext j
    by_cases hj : b j = b₀ j
    · simp [hj]
    · simp only [mem_filter, mem_univ, true_and, ne_eq, hj, not_false_eq_true, ite_true]
      cases hb : b j <;> cases hb' : b₀ j <;> simp_all
  obtain ⟨r, hr⟩ := all (univ.filter fun j => b j ≠ b₀ j) x (by rw [← e, hb])
  exact ⟨r, hr.trans e.symm⟩

/-- For each input, the output shares other than the last one determine the random value. -/
theorem inj (h : MinRefresh c) (x : Fin (m + 1) → Bool) {r r' : R}
    (hr : ∀ j ∈ univ.erase (Fin.last m), c x r j = c x r' j) : r = r' := by
  let φ : R → Fin m → Bool := fun r j => c x r j.castSucc
  have hs : Function.Surjective φ := by
    intro b
    have par (t : Bool) : parity (Fin.snoc b t : Fin (m + 1) → Bool) = parity b * sg t := by
      simp [parity, Fin.prod_univ_castSucc]
    obtain ⟨t, ht⟩ : ∃ t, parity (Fin.snoc b t : Fin (m + 1) → Bool) = parity x := by
      have h1 := parity_mul_self b
      have h2 := parity_mul_self x
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1) with e1 | e1 <;>
        rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h2) with e2 | e2
      · exact ⟨false, by rw [par, e1, e2]; rfl⟩
      · exact ⟨true, by rw [par, e1, e2]; rfl⟩
      · exact ⟨true, by rw [par, e1, e2]; rfl⟩
      · exact ⟨false, by rw [par, e1, e2]; rfl⟩
    obtain ⟨r, hr⟩ := h.surj x _ ht
    exact ⟨r, funext fun j => by simp [φ, hr]⟩
  have hcard : Fintype.card R = Fintype.card (Fin m → Bool) := by
    apply le_antisymm
    · simpa using h.card
    · exact Fintype.card_le_of_surjective φ hs
  have hb := (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hs, hcard⟩
  exact hb.injective (funext fun j => hr _ (by simp [Fin.castSucc_ne_last]))

/-- For each input, for each set `J` of at most `m - 1` positions, and for each position `p` that is not
in `J`, there are two random values with these properties: the output shares in `J` are equal, and the
output share `p` is different. This is a statement about the existence of values. It is not a
statement about a distribution. -/
theorem exists_change (h : MinRefresh c) (x : Fin (m + 1) → Bool) (J : Finset (Fin (m + 1)))
    (hJ : J.card + 1 ≤ m) {p : Fin (m + 1)} (hp : p ∉ J) :
    ∃ r r', (∀ j ∈ J, c x r j = c x r' j) ∧ c x r p ≠ c x r' p := by
  classical
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨l, hl⟩ : ∃ l, l ∉ insert p J := by
    by_contra hall
    push Not at hall
    have : (insert p J).card = m + 1 := by
      rw [eq_univ_iff_forall.mpr hall, card_univ, Fintype.card_fin]
    have := card_insert_le p J
    omega
  rw [mem_insert, not_or] at hl
  obtain ⟨r', hr'⟩ := h.surj x (flipAt (flipAt (c x r) p) l) (by
    rw [parity_flipAt, parity_flipAt, neg_neg, h.correct])
  refine ⟨r, r', fun j hj => ?_, ?_⟩
  · have h1 : j ≠ l := by rintro rfl; exact hl.2 hj
    have h2 : j ≠ p := by rintro rfl; exact hp hj
    rw [hr', flipAt_ne _ h1, flipAt_ne _ h2]
  · rw [hr', flipAt_ne _ (Ne.symm hl.1), flipAt_same]
    cases c x r p <;> simp

/-- The sum of signs for a wire and the XOR of the output shares in `A`. The sum is for all random
values. It has no normalization: a division by the number of the random values gives the
correlation. -/
def corr (c : (Fin (m + 1) → Bool) → R → Fin (m + 1) → Bool)
    (f : (Fin (m + 1) → Bool) → R → Bool) (x : Fin (m + 1) → Bool)
    (A : Finset (Fin (m + 1))) : ℤ :=
  ∑ r, sg (f x r) * ∏ j ∈ A, sg (c x r j)

variable {f : (Fin (m + 1) → Bool) → R → Bool}

omit [Nonempty R] in
theorem corr_congr (hf : OneShare c f) (A : Finset (Fin (m + 1))) (hA : A.card + 1 ≤ m) :
    ∃ i, ∀ x x', x i = x' i → ∀ B ⊆ A, corr c f x B = corr c f x' B := by
  obtain ⟨i, hi⟩ := hf A hA
  refine ⟨i, fun x x' hx B hB => ?_⟩
  obtain ⟨e, he⟩ := hi x x' hx
  rw [corr, corr]
  refine Eq.trans ?_ (Equiv.sum_comp e fun r => sg (f x' r) * ∏ j ∈ B, sg (c x' r j))
  refine sum_congr rfl fun r _ => ?_
  rw [(he r).1]
  congr 1
  exact prod_congr rfl fun j hj => by rw [(he r).2 j (hB hj)]

omit [Nonempty R] in
theorem corr_compl (h : MinRefresh c) (x : Fin (m + 1) → Bool) (A : Finset (Fin (m + 1))) :
    corr c f x Aᶜ = parity x * corr c f x A := by
  rw [corr, corr, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have e : (∏ j ∈ A, sg (c x r j)) * ∏ j ∈ Aᶜ, sg (c x r j) = parity x :=
    (prod_mul_prod_compl A _).trans (h.correct x r)
  have s : (∏ j ∈ A, sg (c x r j)) * ∏ j ∈ A, sg (c x r j) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => sg_mul_self _
  rw [← e]
  calc sg (f x r) * ∏ j ∈ Aᶜ, sg (c x r j)
      = sg (f x r) * ((∏ j ∈ A, sg (c x r j)) * ∏ j ∈ A, sg (c x r j)) *
          ∏ j ∈ Aᶜ, sg (c x r j) := by rw [s, mul_one]
    _ = _ := by ring

omit [Nonempty R] in
/-- **Step 2.** The sum of signs is zero for each set of `2` to `m - 1` output shares. -/
theorem corr_eq_zero (h : MinRefresh c) (hf : OneShare c f) (x : Fin (m + 1) → Bool)
    (A : Finset (Fin (m + 1))) (h2 : 2 ≤ A.card) (hA : A.card + 1 ≤ m) : corr c f x A = 0 := by
  classical
  have hAc : Aᶜ.card + 1 ≤ m := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := corr_congr hf A hA
  obtain ⟨i', hi'⟩ := corr_congr hf Aᶜ hAc
  obtain ⟨l, hl⟩ : ∃ l : Fin (m + 1), l ∉ ({i, i'} : Finset _) := by
    by_contra hall
    push Not at hall
    have e : ({i, i'} : Finset (Fin (m + 1))).card = m + 1 := by
      rw [eq_univ_iff_forall.mpr hall, card_univ, Fintype.card_fin]
    have := card_le_two (a := i) (b := i')
    have := h.three
    omega
  rw [mem_insert, mem_singleton, not_or] at hl
  have e1 := hi x (flipAt x l) (flipAt_ne x (Ne.symm hl.1)).symm A Subset.rfl
  have e2 := hi' x (flipAt x l) (flipAt_ne x (Ne.symm hl.2)).symm Aᶜ Subset.rfl
  rw [h.corr_compl, h.corr_compl, parity_flipAt, ← e1] at e2
  have : parity x * corr c f x A = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (parity_ne_zero x)

/-- **Step 3.** The inversion formula. -/
theorem inversion (h : MinRefresh c) (hf : OneShare c f) (x : Fin (m + 1) → Bool) (r₀ : R) :
    2 ^ m * sg (f x r₀) = corr c f x ∅ + ∑ j, corr c f x {j} * sg (c x r₀ j) := by
  classical
  let U : Finset (Fin (m + 1)) := univ.erase (Fin.last m)
  have hU : U.card = m := by simp [U]
  have three := h.three
  -- The complete inversion formula.
  have full : ∑ A ∈ U.powerset, corr c f x A * ∏ j ∈ A, sg (c x r₀ j) =
      2 ^ m * sg (f x r₀) := by
    calc ∑ A ∈ U.powerset, corr c f x A * ∏ j ∈ A, sg (c x r₀ j)
        = ∑ A ∈ U.powerset, ∑ r, sg (f x r) * ∏ j ∈ A, (sg (c x r j) * sg (c x r₀ j)) := by
          refine sum_congr rfl fun A _ => ?_
          rw [corr, sum_mul]
          exact sum_congr rfl fun r _ => by rw [prod_mul_distrib, mul_assoc]
      _ = ∑ r, sg (f x r) * ∏ j ∈ U, (1 + sg (c x r j) * sg (c x r₀ j)) := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => by rw [← mul_sum, prod_one_add]
      _ = sg (f x r₀) * ∏ j ∈ U, (1 + sg (c x r₀ j) * sg (c x r₀ j)) := by
          refine sum_eq_single r₀ (fun r _ hr => ?_) (fun hr => absurd (mem_univ _) hr)
          obtain ⟨j, hj, hne⟩ : ∃ j ∈ U, c x r j ≠ c x r₀ j := by
            by_contra hall
            push Not at hall
            exact hr (h.inj x hall)
          rw [prod_eq_zero hj, mul_zero]
          cases h1 : c x r j <;> cases h2 : c x r₀ j <;> simp_all [sg]
      _ = 2 ^ m * sg (f x r₀) := by
          rw [prod_congr rfl (fun j _ => by rw [sg_mul_self, one_add_one_eq_two]),
            prod_const, hU, mul_comm]
  -- Only the empty set, the sets with one element, and `U` give a term.
  let S : Finset (Finset (Fin (m + 1))) := insert ∅ (insert U (U.image fun j => {j}))
  have hS : S ⊆ U.powerset := by
    intro A hA
    rw [mem_powerset]
    rcases mem_insert.mp hA with rfl | hA
    · exact empty_subset _
    rcases mem_insert.mp hA with rfl | hA
    · exact Subset.rfl
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hA
    exact singleton_subset_iff.mpr hj
  have reduce := sum_subset hS (f := fun A => corr c f x A * ∏ j ∈ A, sg (c x r₀ j))
    (fun A hA hAS => by
      rw [mem_powerset] at hA
      have h0 : A ≠ ∅ := fun e => hAS (e ▸ mem_insert_self _ _)
      have h1 : A.card ≠ 1 := fun e => by
        obtain ⟨j, rfl⟩ := card_eq_one.mp e
        exact hAS (mem_insert_of_mem (mem_insert_of_mem
          (mem_image_of_mem _ (singleton_subset_iff.mp hA))))
      have hm : A.card ≠ m := fun e => hAS (mem_insert_of_mem (mem_insert.mpr
        (.inl (eq_of_subset_of_card_le hA (hU.trans e.symm).le))))
      have hle := card_le_card hA
      have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp h0)
      rw [hU] at hle
      rw [h.corr_eq_zero hf x A (by omega) (by omega), zero_mul])
  have n1 : (∅ : Finset (Fin (m + 1))) ∉ insert U (U.image fun j => {j}) := by
    rw [mem_insert, not_or]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg Finset.card e
      rw [card_empty, hU] at this
      omega
    · obtain ⟨j, -, hj⟩ := mem_image.mp e
      have := congrArg Finset.card hj
      rw [card_empty, card_singleton] at this
      omega
  have n2 : U ∉ U.image fun j => ({j} : Finset (Fin (m + 1))) := by
    intro e
    obtain ⟨j, -, hj⟩ := mem_image.mp e
    have := congrArg Finset.card hj
    rw [card_singleton, hU] at this
    omega
  rw [← full, ← reduce, sum_insert n1, sum_insert n2,
    sum_image (fun a _ b _ e => singleton_injective e), prod_empty, mul_one]
  congr 1
  have hUc : U = {Fin.last m}ᶜ := by
    ext j
    simp [U]
  have hlast : corr c f x U * ∏ j ∈ U, sg (c x r₀ j) =
      corr c f x {Fin.last m} * sg (c x r₀ (Fin.last m)) := by
    have e : sg (c x r₀ (Fin.last m)) * ∏ j ∈ U, sg (c x r₀ j) = parity x :=
      (mul_prod_erase univ (fun j => sg (c x r₀ j)) (mem_univ (Fin.last m))).trans
        (h.correct x r₀)
    have e' : ∏ j ∈ U, sg (c x r₀ j) = parity x * sg (c x r₀ (Fin.last m)) := by
      rw [← e]
      calc ∏ j ∈ U, sg (c x r₀ j)
          = (sg (c x r₀ (Fin.last m)) * sg (c x r₀ (Fin.last m))) *
              ∏ j ∈ U, sg (c x r₀ j) := by rw [sg_mul_self, one_mul]
        _ = _ := by ring
    rw [e', hUc, h.corr_compl]
    calc parity x * corr c f x {Fin.last m} * (parity x * sg (c x r₀ (Fin.last m)))
        = (parity x * parity x) * (corr c f x {Fin.last m} * sg (c x r₀ (Fin.last m))) := by ring
      _ = _ := by rw [parity_mul_self, one_mul]
  rw [hlast, ← add_sum_erase univ (fun j => corr c f x {j} * sg (c x r₀ j))
    (mem_univ (Fin.last m))]
  congr 1
  exact sum_congr rfl fun j _ => by rw [prod_singleton]

omit [Nonempty R] in
/-- One input share is sufficient for all coefficients of the inversion formula. -/
theorem exists_share (h : MinRefresh c) (hf : OneShare c f) :
    ∃ i, ∀ x x', x i = x' i →
      corr c f x ∅ = corr c f x' ∅ ∧ ∀ p, corr c f x {p} = corr c f x' {p} := by
  classical
  let Dep (i : Fin (m + 1)) (A : Finset (Fin (m + 1))) : Prop :=
    ∀ x x', x i = x' i → corr c f x A = corr c f x' A
  have pair : ∀ p q, ∃ i, Dep i ∅ ∧ Dep i {p} ∧ Dep i {q} := by
    intro p q
    obtain ⟨i, hi⟩ := corr_congr hf {p, q} (by
      have := card_le_two (a := p) (b := q)
      have := h.three
      omega)
    exact ⟨i, fun x x' hx => hi x x' hx _ (empty_subset _),
      fun x x' hx => hi x x' hx _ (by simp), fun x x' hx => hi x x' hx _ (by simp)⟩
  -- A coefficient that depends on two different shares is constant.
  have const : ∀ {i i'} A, i ≠ i' → Dep i A → Dep i' A → ∀ l, Dep l A := by
    intro i i' A hne hi hi' l x x' _
    refine (hi x (Function.update x' i (x i)) (by simp)).trans (hi' _ x' ?_)
    simp [Ne.symm hne]
  by_cases hall : ∀ A, (A = ∅ ∨ ∃ p, A = {p}) → ∀ l, Dep l A
  · exact ⟨0, fun x x' hx => ⟨hall ∅ (.inl rfl) 0 x x' hx,
      fun p => hall {p} (.inr ⟨p, rfl⟩) 0 x x' hx⟩⟩
  · push Not at hall
    obtain ⟨A, hA, l, hl⟩ := hall
    have hp : ∀ q, ∃ i, Dep i A ∧ Dep i ∅ ∧ Dep i {q} := by
      intro q
      rcases hA with rfl | ⟨p, rfl⟩
      · exact (pair 0 q).imp fun i hi => ⟨hi.1, hi.1, hi.2.2⟩
      · exact (pair p q).imp fun i hi => ⟨hi.2.1, hi.1, hi.2.2⟩
    obtain ⟨i, hiA, hi0, -⟩ := hp 0
    refine ⟨i, fun x x' hx => ⟨hi0 x x' hx, fun q => ?_⟩⟩
    obtain ⟨i', hiA', -, hq⟩ := hp q
    have : i' = i := by
      by_contra hne
      exact hl (const A hne hiA' hiA l)
    exact hq x x' (this ▸ hx)

/-- **Step 4: the wires of a refresh gadget with the minimal randomness.**
For each input, a wire is a constant, or it is one output share or its complement. -/
theorem wire_const_or_output (h : MinRefresh c) (hf : OneShare c f) (x : Fin (m + 1) → Bool) :
    (∀ r r', f x r = f x r') ∨ ∃ p, ∀ r r', f x r = f x r' ↔ c x r p = c x r' p := by
  classical
  obtain ⟨i, hi⟩ := h.exists_share hf
  let α : Fin (m + 1) → ℤ := fun p => corr c f x {p}
  let β : ℤ := corr c f x ∅
  have three := h.three
  have hN : (0 : ℤ) < 2 ^ m := by positivity
  generalize hNdef : (2 : ℤ) ^ m = N at hN
  -- The formula gives `N` or `-N` for each choice of the signs.
  have val : ∀ b : Fin (m + 1) → Bool, β + ∑ p, α p * sg (b p) = N ∨
      β + ∑ p, α p * sg (b p) = -N := by
    intro b
    obtain ⟨x', hx', hb⟩ : ∃ x', x i = x' i ∧ parity b = parity x' := by
      by_cases hb : parity b = parity x
      · exact ⟨x, rfl, hb⟩
      · obtain ⟨l, hl⟩ : ∃ l, l ≠ i := by
          by_cases h0 : i = 0
          · exact ⟨Fin.last m, fun e => by
              have := congrArg Fin.val (e.trans h0)
              simp at this
              omega⟩
          · exact ⟨0, Ne.symm h0⟩
        refine ⟨flipAt x l, (flipAt_ne x (Ne.symm hl)).symm, ?_⟩
        rw [parity_flipAt]
        rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (parity_mul_self b)) with e1 | e1 <;>
          rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (parity_mul_self x)) with e2 | e2 <;>
          rw [e1, e2] at hb ⊢ <;> simp at hb ⊢
    obtain ⟨r, hr⟩ := h.surj x' b hb
    have e := h.inversion hf x' r
    rw [← (hi x x' hx').1, hr, hNdef] at e
    simp only [← (hi x x' hx').2] at e
    change N * sg (f x' r) = β + ∑ p, α p * sg (b p) at e
    rw [← e]
    cases f x' r
    · exact .inl (by simp [sg])
    · exact .inr (by simp [sg])
  have change1 : ∀ (b : Fin (m + 1) → Bool) p, ∑ j, α j * sg (flipAt b p j) =
      (∑ j, α j * sg (b j)) - 2 * (α p * sg (b p)) := by
    intro b p
    rw [← add_sum_erase univ _ (mem_univ p),
      ← add_sum_erase univ (fun j => α j * sg (b j)) (mem_univ p), flipAt_same, sg_not,
      sum_congr rfl (fun j hj => by rw [flipAt_ne b (ne_of_mem_erase hj)])]
    ring
  -- At most one coefficient is not zero.
  have one : ∀ p q, p ≠ q → α p = 0 ∨ α q = 0 := by
    intro p q hpq
    by_contra hne
    push Not at hne
    let b : Fin (m + 1) → Bool := fun _ => false
    have s : ∀ j, sg (b j) = 1 := fun _ => rfl
    have v0 := val b
    have v1 := val (flipAt b p)
    have v2 := val (flipAt b q)
    have v3 := val (flipAt (flipAt b p) q)
    rw [change1, flipAt_ne _ (Ne.symm hpq), change1] at v3
    rw [change1] at v1 v2
    have sp : sg (b p) = 1 := s p
    have sq : sg (b q) = 1 := s q
    rw [sp] at v1 v3
    rw [sq] at v2
    obtain ⟨hp, hq⟩ := hne
    generalize ∑ j, α j * sg (b j) = S at v0 v1 v2 v3
    generalize α p = a at hp v1 v3
    generalize α q = a' at hq v2 v3
    omega
  have eq : ∀ r, N * sg (f x r) = β + ∑ p, α p * sg (c x r p) := fun r =>
    hNdef ▸ h.inversion hf x r
  have canc : ∀ r r', N * sg (f x r) = N * sg (f x r') ↔ f x r = f x r' := fun r r' =>
    ⟨fun e => sg_inj.mp (mul_left_cancel₀ hN.ne' e), fun e => by rw [e]⟩
  by_cases hα : ∀ p, α p = 0
  · left
    intro r r'
    rw [← canc, eq, eq]
    simp [hα]
  · right
    push Not at hα
    obtain ⟨p, hp⟩ := hα
    refine ⟨p, fun r r' => ?_⟩
    have single : ∀ r, ∑ q, α q * sg (c x r q) = α p * sg (c x r p) := fun r =>
      sum_eq_single p (fun q _ hq => by
        rw [(one q p hq).resolve_right hp, zero_mul]) (fun hm => absurd (mem_univ _) hm)
    rw [← canc, eq, eq, single, single, add_right_inj]
    exact ⟨fun e => sg_inj.mp (mul_left_cancel₀ hp e), fun e => by rw [e]⟩

end MinRefresh

end Core

section Gadget

variable {m : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

/-- A correct strongly non-interfering refresh gadget with the minimal randomness has the
properties of `MinRefresh`. -/
theorem IsSNI.minRefresh {G : Gadget (Fin 1) (Fin 1) (m + 1) (m + 1) Bool R W} (hm : 3 ≤ m)
    (hS : IsSNI G m) (hI : Implements G (boolEncoding (m + 1)) (boolEncoding (m + 1))
      (fun s _ => s 0)) (hR : Fintype.card R ≤ 2 ^ m) :
    MinRefresh (fun x r => G.output (fun _ => x) r 0) where
  three := hm
  correct x r := by
    rw [← sg_boolEncoding, ← sg_boolEncoding, hI]
  outputs A hA x x' := by
    classical
    obtain ⟨S, hc, hsim⟩ := hS ∅ (A.image fun j => (0, j)) (by
      rw [card_empty, Nat.zero_add]
      exact card_image_le.trans hA)
    obtain ⟨e, he⟩ := (hsim (fun _ => x) (fun _ => x') (fun i j hj => by
      rw [card_eq_zero.mp (Nat.le_zero.mp (hc i))] at hj
      exact absurd hj (notMem_empty _))).exists_equiv
    refine ⟨e, fun r j hj => ?_⟩
    exact congrFun (he r) ⟨G.out 0 j, mem_union_right _
      (mem_image_of_mem (fun p : Fin 1 × Fin (m + 1) => G.out p.1 p.2)
        (mem_image_of_mem (fun j => ((0 : Fin 1), j)) hj))⟩
  card := hR

/-- Each wire of a strongly non-interfering gadget has the property `OneShare`. -/
theorem IsSNI.oneShare {G : Gadget (Fin 1) (Fin 1) (m + 1) (m + 1) Bool R W} (hS : IsSNI G m)
    (w : W) : OneShare (fun x r => G.output (fun _ => x) r 0)
      (fun x r => G.wire w (fun _ => x) r) := by
  classical
  intro A hA
  obtain ⟨S, hc, hsim⟩ := hS {w} (A.image fun j => (0, j)) (by
    have : (A.image fun j => ((0 : Fin 1), j)).card ≤ A.card := card_image_le
    rw [card_singleton]
    omega)
  obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (by simpa using hc 0)
  refine ⟨i, fun x x' hx => ?_⟩
  obtain ⟨e, he⟩ := (hsim (fun _ => x) (fun _ => x') (fun l j hj => by
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [mem_singleton.mp (hi hj)]
    exact hx)).exists_equiv
  refine ⟨e, fun r => ⟨?_, fun j hj => ?_⟩⟩
  · exact congrFun (he r) ⟨w, mem_union_left _ (mem_singleton_self w)⟩
  · exact congrFun (he r) ⟨G.out 0 j, mem_union_right _
      (mem_image_of_mem (fun p : Fin 1 × Fin (m + 1) => G.out p.1 p.2)
        (mem_image_of_mem (fun j => ((0 : Fin 1), j)) hj))⟩

/-- **The wires of a refresh gadget on bits with the minimal randomness.**
Let a refresh gadget with `m + 1 ≥ 4` shares be correct and `m`-SNI. Let the number of its random
values be at least 1 and at most `2 ^ m`. Then for each input, each wire is a constant, or it is one
output share or the complement of one output share. The index of the output share and the complement
can depend on the input. The statement holds for each gate model. -/
theorem wire_rigid [Nonempty R] {G : Gadget (Fin 1) (Fin 1) (m + 1) (m + 1) Bool R W}
    (hm : 3 ≤ m) (hS : IsSNI G m)
    (hI : Implements G (boolEncoding (m + 1)) (boolEncoding (m + 1)) (fun s _ => s 0))
    (hR : Fintype.card R ≤ 2 ^ m) (w : W) (x : Fin (m + 1) → Bool) :
    (∀ r r', G.wire w (fun _ => x) r = G.wire w (fun _ => x) r') ∨
      ∃ p, ∀ r r', G.wire w (fun _ => x) r = G.wire w (fun _ => x) r' ↔
        G.output (fun _ => x) r 0 p = G.output (fun _ => x) r' 0 p :=
  (hS.minRefresh hm hI hR).wire_const_or_output (hS.oneShare w) x

end Gadget

end Masking
