/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The failure function of a family of wire sets

In the random probing model, each wire of a circuit leaks with the probability `p`, and the
leakage events are independent. Let `L` be the set of the wires that can leak, and let `s` be
its size. A set `P ⊆ L` is the set of the leaking wires with the probability
`p ^ |P| * (1 - p) ^ (s - |P|)`.

Let `F` be a family of wire sets: the sets for which a simulation fails. The failure
coefficient `c i` is the number of the sets of size `i` in `F`. The probability that the set of
the leaking wires is in `F` is the failure function `f p = ∑ i, c i * p ^ i * (1 - p) ^ (s - i)`.

The algebraic identities of this file are correct for each element `p` of a commutative ring. The
interpretation as a probability needs an ordered field and `0 ≤ p ≤ 1`.

The type `W` can be a type of labels. A paper can count a value more than one time, for example when
a wire has copies. Then `W` has one label for each copy, and `F` examines the wires of the labels.

This file has the theory that does not depend on a gadget. The file
`Masking.RandomProbing.Security` applies it to the security of a gadget, and the file
`Masking.RandomProbing.Composability` applies it to composition.

## Main definitions

* `Masking.failureCoeff F L i`: the failure coefficient `c i`, a natural number.
* `Masking.failureFn F L p`: the failure function.
* `Masking.HasAmplificationOrder F L d`: `d` is the smallest size of a failure set.

## Main statements

* `Masking.failureFn_eq_sum`: the failure function is the sum of the probabilities of the
  failure sets.
* `Masking.failureFn_le_choose`: the bound with binomial coefficients when no set of at most `t`
  wires is a failure set.
* `Masking.failureFn_mono_prob`: the failure function does not decrease with `p` when the family
  is closed under supersets.
* `Masking.HasAmplificationOrder.le_failureFn`, `Masking.HasAmplificationOrder.failureFn_le`: for
  `0 ≤ p ≤ 1`, the failure function is at least `c d * p ^ d * (1 - p) ^ (s - d)` and at most
  `c d * p ^ d + 2 ^ s * p ^ (d + 1)`. Over the real numbers, these two inequalities say that
  `c d * p ^ d` is the leading term near zero.
* `Masking.failureCoeff_disjSum`, `Masking.failureFn_disjSum`: two disjoint sets of wires.
* `Masking.failureFn_disjSum_le`: the union bound for two independent sets of leaking wires.

## References

* S. Belaïd, J.-S. Coron, E. Prouff, M. Rivain, A. R. Taleb, *Random Probing Security:
  Verification, Composition, Expansion and New Constructions*, CRYPTO 2020, Section 3.1.
* M. Rivain, *On the Provable Security of Cryptographic Implementations*, habilitation thesis,
  2022, Section 6.2.2 and Definition 21.
-/

@[expose] public section

namespace Masking

open Finset

variable {W W₁ W₂ K : Type*}

/-- The failure coefficient `c i`: the number of the subsets of `L` with `i` elements that are
in the family `F`. -/
def failureCoeff (F : Finset W → Prop) [DecidablePred F] (L : Finset W) (i : ℕ) : ℕ :=
  ((L.powersetCard i).filter F).card

/-- The failure function `f p = ∑ i, c i * p ^ i * (1 - p) ^ (|L| - i)`. -/
def failureFn [CommRing K] (F : Finset W → Prop) [DecidablePred F] (L : Finset W) (p : K) : K :=
  ∑ i ∈ range (L.card + 1), (failureCoeff F L i : K) * p ^ i * (1 - p) ^ (L.card - i)

/-- For `P ⊆ L`, the probability that `P` is the set of the leaking wires of `L`. The value has no
meaning if `P` is not a subset of `L`. The sums of this file use the subsets of `L` only. -/
def leakWeight [CommRing K] (L P : Finset W) (p : K) : K :=
  p ^ P.card * (1 - p) ^ (L.card - P.card)

/-! ### Failure coefficients -/

section Coeff

variable (F : Finset W → Prop) [DecidablePred F] (L : Finset W)

/-- The number of the failure sets of size `i` is at most the number of all sets of size `i`. -/
theorem failureCoeff_le_choose (i : ℕ) : failureCoeff F L i ≤ L.card.choose i :=
  (card_filter_le _ _).trans (card_powersetCard i L).le

/-- A failure coefficient is zero exactly if no set of this size is a failure set. -/
theorem failureCoeff_eq_zero_iff (i : ℕ) :
    failureCoeff F L i = 0 ↔ ∀ P ⊆ L, P.card = i → ¬ F P := by
  simp only [failureCoeff, card_eq_zero, filter_eq_empty_iff, mem_powersetCard, and_imp]

/-- No set has more elements than `L`. -/
theorem failureCoeff_eq_zero_of_card_lt {i : ℕ} (h : L.card < i) : failureCoeff F L i = 0 :=
  Nat.le_zero.mp ((failureCoeff_le_choose F L i).trans (Nat.choose_eq_zero_of_lt h).le)

/-- Two families with the same subsets of `L` have the same failure coefficients. -/
theorem failureCoeff_congr {F F' : Finset W → Prop} [DecidablePred F] [DecidablePred F']
    {L : Finset W} (h : ∀ P ⊆ L, (F P ↔ F' P)) (i : ℕ) :
    failureCoeff F L i = failureCoeff F' L i := by
  unfold failureCoeff
  congr 1
  exact filter_congr fun P hP => h P (mem_powersetCard.mp hP).1

/-- Rename the wires. -/
theorem failureCoeff_map (F : Finset W₂ → Prop) [DecidablePred F] (e : W₁ ↪ W₂)
    (L : Finset W₁) (i : ℕ) :
    failureCoeff F (L.map e) i = failureCoeff (fun P => F (P.map e)) L i := by
  unfold failureCoeff
  rw [powersetCard_map, filter_map, card_map]
  rfl

/-- The failure coefficients for two disjoint sets of wires: take the sum over the leaking wires
`P₂` of the second set. -/
theorem failureCoeff_disjSum [DecidableEq W₁] [DecidableEq W₂] (F : Finset (W₁ ⊕ W₂) → Prop)
    [DecidablePred F] (L₁ : Finset W₁) (L₂ : Finset W₂) (i : ℕ) :
    failureCoeff F (L₁.disjSum L₂) i = ∑ P₂ ∈ L₂.powerset,
      if P₂.card ≤ i then failureCoeff (fun P₁ => F (P₁.disjSum P₂)) L₁ (i - P₂.card) else 0 := by
  unfold failureCoeff
  rw [card_eq_sum_card_fiberwise (f := toRight) (t := L₂.powerset)]
  · refine sum_congr rfl fun P₂ hP₂ => ?_
    split
    · next hi =>
      refine card_nbij' toLeft (fun P₁ => P₁.disjSum P₂) ?_ ?_ ?_ ?_
      · intro P hP
        obtain ⟨hP, hr⟩ := mem_filter.mp hP
        obtain ⟨hP, hF⟩ := mem_filter.mp hP
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hP
        have hd : P.toLeft.disjSum P₂ = P := hr ▸ toLeft_disjSum_toRight
        have hc' := congrArg card hd
        rw [card_disjSum, hc] at hc'
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(subset_disjSum.mp hs).1, by omega⟩, ?_⟩
        rwa [hd]
      · intro P₁ hP₁
        obtain ⟨hP₁, hF⟩ := mem_filter.mp hP₁
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hP₁
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨disjSum_mono hs (mem_powerset.mp hP₂), ?_⟩, hF⟩, toRight_disjSum⟩
        rw [card_disjSum, hc]
        omega
      · intro P hP
        obtain ⟨_, hr⟩ := mem_filter.mp hP
        exact hr ▸ toLeft_disjSum_toRight
      · intro P₁ _
        exact toLeft_disjSum
    · next hi =>
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun P hP hr => hi ?_)
      have hc := (mem_powersetCard.mp (mem_filter.mp hP).1).2
      rw [← hr, ← hc]
      exact card_toRight_le
  · intro P hP
    exact mem_powerset.mpr
      (subset_disjSum.mp (mem_powersetCard.mp (mem_filter.mp hP).1).1).2

end Coeff

/-! ### The failure function as a probability -/

section Sum

variable [CommRing K] (F : Finset W → Prop) [DecidablePred F] (L : Finset W) (p : K)

/-- The failure function is the sum of the probabilities of the failure sets. -/
theorem failureFn_eq_sum :
    failureFn F L p = ∑ P ∈ L.powerset, if F P then leakWeight L P p else 0 := by
  rw [sum_powerset]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_congr rfl (g := fun _ => p ^ i * (1 - p) ^ (L.card - i)), sum_const,
    nsmul_eq_mul, mul_assoc]
  · rfl
  · intro P hP
    rw [leakWeight, (mem_powersetCard.mp (mem_filter.mp hP).1).2]

/-- The probabilities of all sets of leaking wires add up to one. -/
theorem sum_leakWeight : ∑ P ∈ L.powerset, leakWeight L P p = 1 := by
  have h := sum_pow_mul_eq_add_pow p (1 - p) L
  simpa [leakWeight] using h

variable {F L} in
/-- Two families with the same subsets of `L` have the same failure function. -/
theorem failureFn_congr {F' : Finset W → Prop} [DecidablePred F']
    (h : ∀ P ⊆ L, (F P ↔ F' P)) : failureFn F L p = failureFn F' L p :=
  sum_congr rfl fun i _ => by rw [failureCoeff_congr h i]

/-- Rename the wires. -/
theorem failureFn_map (F : Finset W₂ → Prop) [DecidablePred F] (e : W₁ ↪ W₂) (L : Finset W₁)
    (p : K) : failureFn F (L.map e) p = failureFn (fun P => F (P.map e)) L p := by
  unfold failureFn
  simp only [card_map, failureCoeff_map]

/-- Examine first if the wire `w` leaks. -/
theorem failureFn_insert [DecidableEq W] {w : W} (hw : w ∉ L) :
    failureFn F (insert w L) p =
      p * failureFn (fun P => F (insert w P)) L p + (1 - p) * failureFn F L p := by
  simp only [failureFn_eq_sum]
  rw [sum_powerset_insert hw, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun P hP => ?_
    have h : w ∉ P := fun h => hw (mem_powerset.mp hP h)
    split
    · simp only [leakWeight, card_insert_of_notMem hw, card_insert_of_notMem h,
        Nat.add_sub_add_right]
      ring
    · simp
  · refine sum_congr rfl fun P hP => ?_
    split
    · have h := card_le_card (mem_powerset.mp hP)
      simp only [leakWeight, card_insert_of_notMem hw]
      rw [show L.card + 1 - P.card = L.card - P.card + 1 by omega]
      ring
    · simp

/-- A wire that does not change the membership in the family does not change the failure
function. A constant wire is an example. -/
theorem failureFn_insert_of_null [DecidableEq W] {w : W} (hw : w ∉ L)
    (h : ∀ P ⊆ L, (F (insert w P) ↔ F P)) :
    failureFn F (insert w L) p = failureFn F L p := by
  rw [failureFn_insert F L p hw, failureFn_congr p h]
  ring

/-- Two disjoint sets of wires leak independently. -/
theorem failureFn_disjSum (F : Finset (W₁ ⊕ W₂) → Prop) [DecidablePred F] (L₁ : Finset W₁)
    (L₂ : Finset W₂) (p : K) :
    failureFn F (L₁.disjSum L₂) p = ∑ P₂ ∈ L₂.powerset, leakWeight L₂ P₂ p *
      ∑ P₁ ∈ L₁.powerset, if F (P₁.disjSum P₂) then leakWeight L₁ P₁ p else 0 := by
  rw [failureFn_eq_sum]
  simp only [mul_sum]
  rw [← sum_product']
  symm
  refine sum_nbij' (fun P => P.2.disjSum P.1) (fun P => (P.toRight, P.toLeft)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h₂, h₁⟩ := mem_product.mp hP
    exact mem_powerset.mpr (disjSum_mono (mem_powerset.mp h₁) (mem_powerset.mp h₂))
  · intro P hP
    have h := subset_disjSum.mp (mem_powerset.mp hP)
    exact mem_product.mpr ⟨mem_powerset.mpr h.2, mem_powerset.mpr h.1⟩
  · intro P _
    simp
  · intro P _
    exact toLeft_disjSum_toRight
  · intro P hP
    obtain ⟨h₂, h₁⟩ := mem_product.mp hP
    have c₁ := card_le_card (mem_powerset.mp h₁)
    have c₂ := card_le_card (mem_powerset.mp h₂)
    split
    · simp only [leakWeight, card_disjSum]
      rw [show L₁.card + L₂.card - (P.2.card + P.1.card) =
        (L₁.card - P.2.card) + (L₂.card - P.1.card) by omega]
      ring
    · simp

end Sum

/-! ### Bounds -/

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {F F' : Finset W → Prop} [DecidablePred F] [DecidablePred F'] {L : Finset W} {p : K}

/-- The probability of a set of leaking wires is not negative. -/
theorem leakWeight_nonneg (L P : Finset W) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : 0 ≤ leakWeight L P p :=
  mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)

/-- The failure function is not negative. -/
theorem failureFn_nonneg (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : 0 ≤ failureFn F L p := by
  rw [failureFn_eq_sum]
  refine sum_nonneg fun P _ => ?_
  split
  · exact leakWeight_nonneg L P h₀ h₁
  · exact le_rfl

/-- The failure function does not decrease when the family becomes larger. -/
theorem failureFn_mono (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (h : ∀ P ⊆ L, F P → F' P) :
    failureFn F L p ≤ failureFn F' L p := by
  simp only [failureFn_eq_sum]
  refine sum_le_sum fun P hP => ?_
  by_cases hF : F P
  · rw [ite_eq_left hF, ite_eq_left (h P (mem_powerset.mp hP) hF)]
  · rw [ite_eq_right hF]
    split
    · exact leakWeight_nonneg L P h₀ h₁
    · exact le_rfl

/-- The failure function is at most one. -/
theorem failureFn_le_one (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : failureFn F L p ≤ 1 := by
  refine (failureFn_mono (F' := fun _ => True) h₀ h₁ fun _ _ _ => trivial).trans ?_
  rw [failureFn_eq_sum]
  simp only [ite_true]
  exact (sum_leakWeight L p).le

/-- If the empty set is not a failure set and `p < 1`, the failure function is smaller than one:
with a positive probability, no wire leaks. -/
theorem failureFn_lt_one (h₀ : 0 ≤ p) (h₁ : p < 1) (h : ¬ F ∅) : failureFn F L p < 1 := by
  rw [failureFn_eq_sum, ← sum_leakWeight L p]
  refine sum_lt_sum (fun P _ => ?_) ⟨∅, empty_mem_powerset L, ?_⟩
  · split
    · exact le_rfl
    · exact leakWeight_nonneg L P h₀ h₁.le
  · rw [ite_eq_right h, leakWeight, card_empty, pow_zero, one_mul]
    exact pow_pos (sub_pos.mpr h₁) _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- When each set is in the family, the failure probability is one. -/
theorem failureFn_eq_one (h : ∀ P ⊆ L, F P) : failureFn F L p = 1 := by
  rw [failureFn_congr (F' := fun _ => True) p fun P hP => iff_true_intro (h P hP),
    failureFn_eq_sum]
  simp only [ite_true]
  exact sum_leakWeight L p

/-- For a family that is closed under supersets, the failure function does not decrease when the
leakage probability increases. -/
theorem failureFn_mono_prob [DecidableEq W] {q : K} (h₀ : 0 ≤ p) (hpq : p ≤ q) (h₁ : q ≤ 1)
    (hF : ∀ P Q, P ⊆ Q → F P → F Q) : failureFn F L p ≤ failureFn F L q := by
  revert F
  induction L using Finset.induction_on with
  | empty =>
    intro F _ _
    simp [failureFn]
  | @insert w L hw ih =>
    intro F instF hF
    rw [failureFn_insert F L p hw, failureFn_insert F L q hw]
    have a := ih (F := fun P => F (insert w P)) fun P Q h => hF _ _ (insert_subset_insert w h)
    have b := ih (F := F) hF
    have c : failureFn F L p ≤ failureFn (fun P => F (insert w P)) L p :=
      failureFn_mono h₀ (hpq.trans h₁) fun P _ => hF _ _ (subset_insert w P)
    have hp := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hpq)
    have hq := mul_le_mul_of_nonneg_left a (h₀.trans hpq)
    have hr := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h₁)
    linarith

/-- If no set of at most `t` wires is a failure set, the failure function is at most the
probability that more than `t` wires leak. -/
theorem failureFn_le_choose (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {t : ℕ}
    (h : ∀ P ⊆ L, P.card ≤ t → ¬ F P) :
    failureFn F L p ≤
      ∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i) := by
  have hs : Ioc t L.card ⊆ range (L.card + 1) := fun i hi => by
    have := (mem_Ioc.mp hi).2
    exact mem_range.mpr (by omega)
  unfold failureFn
  rw [← sum_subset hs]
  · refine sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h₀ _))
      (pow_nonneg (sub_nonneg.mpr h₁) _)
    exact_mod_cast failureCoeff_le_choose F L i
  · intro i hi hn
    have hi' : i ≤ t := by
      by_contra hc
      exact hn (mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
    rw [(failureCoeff_eq_zero_iff F L i).mpr fun P hP hc => h P hP (hc.trans_le hi')]
    simp

/-- The simpler form of the bound: remove the factors `(1 - p) ^ (|L| - i)`. -/
theorem sum_choose_le (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (s t : ℕ) :
    ∑ i ∈ Ioc t s, (s.choose i : K) * p ^ i * (1 - p) ^ (s - i) ≤
      ∑ i ∈ Ioc t s, (s.choose i : K) * p ^ i :=
  sum_le_sum fun _ _ => mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀ _))
    (pow_le_one₀ (sub_nonneg.mpr h₁) (sub_le_self _ h₀))

end Order

/-! ### The amplification order -/

/-- `d` is the amplification order: a failure set of size `d` exists, and no smaller set is a
failure set. -/
structure HasAmplificationOrder (F : Finset W → Prop) [DecidablePred F] (L : Finset W)
    (d : ℕ) : Prop where
  /-- A failure set of size `d` exists. -/
  coeff_ne_zero : failureCoeff F L d ≠ 0
  /-- No smaller set is a failure set. -/
  coeff_eq_zero : ∀ i < d, failureCoeff F L i = 0

/-- A finite check decides the amplification order. -/
instance HasAmplificationOrder.decidable (F : Finset W → Prop) [DecidablePred F] (L : Finset W)
    (d : ℕ) : Decidable (HasAmplificationOrder F L d) :=
  decidable_of_iff (failureCoeff F L d ≠ 0 ∧ ∀ i < d, failureCoeff F L i = 0)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

section Amplification

variable {F : Finset W → Prop} [DecidablePred F] {L : Finset W} {d : ℕ}

/-- The amplification order in terms of sets. -/
theorem hasAmplificationOrder_iff :
    HasAmplificationOrder F L d ↔
      (∃ P ⊆ L, P.card = d ∧ F P) ∧ ∀ P ⊆ L, P.card < d → ¬ F P := by
  constructor
  · intro h
    constructor
    · by_contra hn
      push Not at hn
      exact h.coeff_ne_zero ((failureCoeff_eq_zero_iff F L d).mpr hn)
    · exact fun P hP hc => (failureCoeff_eq_zero_iff F L _).mp (h.coeff_eq_zero _ hc) P hP rfl
  · rintro ⟨⟨P, hP, hc, hF⟩, h⟩
    exact ⟨fun h0 => (failureCoeff_eq_zero_iff F L d).mp h0 P hP hc hF,
      fun i hi => (failureCoeff_eq_zero_iff F L i).mpr fun Q hQ hq => h Q hQ (hq.trans_lt hi)⟩

/-- A family has at most one amplification order. -/
theorem HasAmplificationOrder.unique {d' : ℕ} (h : HasAmplificationOrder F L d)
    (h' : HasAmplificationOrder F L d') : d = d' := by
  rcases lt_trichotomy d d' with hd | hd | hd
  · exact absurd (h'.coeff_eq_zero d hd) h.coeff_ne_zero
  · exact hd
  · exact absurd (h.coeff_eq_zero d' hd) h'.coeff_ne_zero

/-- The amplification order is at most the number of wires that can leak. -/
theorem HasAmplificationOrder.le_card (h : HasAmplificationOrder F L d) : d ≤ L.card := by
  by_contra hc
  exact h.coeff_ne_zero (failureCoeff_eq_zero_of_card_lt F L (Nat.lt_of_not_ge hc))

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

/-- The lower bound with the leading coefficient. -/
theorem HasAmplificationOrder.le_failureFn (h : HasAmplificationOrder F L d) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) :
    (failureCoeff F L d : K) * p ^ d * (1 - p) ^ (L.card - d) ≤ failureFn F L p := by
  have hd := h.le_card
  exact single_le_sum (f := fun i => (failureCoeff F L i : K) * p ^ i * (1 - p) ^ (L.card - i))
    (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀ _))
      (pow_nonneg (sub_nonneg.mpr h₁) _)) (mem_range.mpr (by omega))

/-- The upper bound with the leading coefficient. The second term has the order `d + 1`. -/
theorem HasAmplificationOrder.failureFn_le (h : HasAmplificationOrder F L d) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) :
    failureFn F L p ≤ (failureCoeff F L d : K) * p ^ d + 2 ^ L.card * p ^ (d + 1) := by
  have hq : (0 : K) ≤ 1 - p := sub_nonneg.mpr h₁
  have hq' : 1 - p ≤ 1 := sub_le_self _ h₀
  have term (i : ℕ) : (failureCoeff F L i : K) * p ^ i * (1 - p) ^ (L.card - i) ≤
      (if i = d then (failureCoeff F L d : K) * p ^ d else 0) +
        (L.card.choose i : K) * p ^ (d + 1) := by
    have hc : (0 : K) ≤ (L.card.choose i : K) * p ^ (d + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀ _)
    rcases lt_trichotomy i d with hi | rfl | hi
    · rw [h.coeff_eq_zero i hi, ite_eq_right hi.ne]
      simpa using hc
    · rw [ite_eq_left rfl]
      exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀ _))
        (pow_le_one₀ hq hq')).trans (le_add_of_nonneg_right hc)
    · rw [ite_eq_right hi.ne', zero_add]
      refine (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀ _))
        (pow_le_one₀ hq hq')).trans ?_
      exact mul_le_mul (by exact_mod_cast failureCoeff_le_choose F L i)
        (pow_le_pow_of_le_one h₀ h₁ hi) (pow_nonneg h₀ _) (Nat.cast_nonneg _)
  refine (sum_le_sum fun i _ => term i).trans ?_
  have hd := h.le_card
  rw [sum_add_distrib, sum_ite_eq' (range (L.card + 1)) d, ite_eq_left (mem_range.mpr (by omega)),
    ← sum_mul]
  have hs : (∑ i ∈ range (L.card + 1), (L.card.choose i : K)) = 2 ^ L.card := by
    exact_mod_cast Nat.sum_range_choose L.card
  rw [hs]

end Amplification

/-! ### The union bound for two independent parts -/

section Union

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

/-- The union bound that composition uses. The wires of `L₁` and of `L₂` leak independently.
The family `F₂` has the failure sets of the second part. If the second part does not fail for
the set `P₂`, the first part must satisfy a condition that can depend on `P₂`: this is the
family `F₁ P₂`. -/
theorem failureFn_disjSum_le {F : Finset (W₁ ⊕ W₂) → Prop} [DecidablePred F]
    {F₂ : Finset W₂ → Prop} [DecidablePred F₂] (F₁ : Finset W₂ → Finset W₁ → Prop)
    [∀ P₂, DecidablePred (F₁ P₂)] {L₁ : Finset W₁} {L₂ : Finset W₂} {ε₁ ε₂ : K}
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hε : 0 ≤ ε₁)
    (hF : ∀ P₁ ⊆ L₁, ∀ P₂ ⊆ L₂, F (P₁.disjSum P₂) → F₂ P₂ ∨ F₁ P₂ P₁)
    (b₁ : ∀ P₂ ⊆ L₂, ¬ F₂ P₂ → failureFn (F₁ P₂) L₁ p ≤ ε₁) (b₂ : failureFn F₂ L₂ p ≤ ε₂) :
    failureFn F (L₁.disjSum L₂) p ≤ ε₁ + ε₂ := by
  have inner (P₂ : Finset W₂) (hP₂ : P₂ ⊆ L₂) :
      (∑ P₁ ∈ L₁.powerset, if F (P₁.disjSum P₂) then leakWeight L₁ P₁ p else 0) ≤
        (if F₂ P₂ then 1 else 0) + ε₁ := by
    rw [← failureFn_eq_sum (fun P₁ => F (P₁.disjSum P₂)) L₁ p]
    by_cases h : F₂ P₂
    · rw [ite_eq_left h]
      exact (failureFn_le_one h₀ h₁).trans (le_add_of_nonneg_right hε)
    · rw [ite_eq_right h, zero_add]
      exact (failureFn_mono h₀ h₁ fun P₁ hP₁ hf => (hF P₁ hP₁ P₂ hP₂ hf).resolve_left h).trans
        (b₁ P₂ hP₂ h)
  rw [failureFn_disjSum]
  calc _ ≤ ∑ P₂ ∈ L₂.powerset, leakWeight L₂ P₂ p * ((if F₂ P₂ then 1 else 0) + ε₁) :=
        sum_le_sum fun P₂ hP₂ => mul_le_mul_of_nonneg_left (inner P₂ (mem_powerset.mp hP₂))
          (leakWeight_nonneg L₂ P₂ h₀ h₁)
    _ = failureFn F₂ L₂ p + ε₁ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_leakWeight, one_mul, mul_ite, mul_one,
          mul_zero, failureFn_eq_sum]
    _ ≤ ε₁ + ε₂ := by
        rw [add_comm]
        exact add_le_add_right b₂ ε₁

end Union

end Masking
