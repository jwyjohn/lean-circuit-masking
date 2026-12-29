/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.BigOperators

/-!
# The lowest bit of a word, and distributions that ignore the higher bits

The XOR and the addition modulo `2 ^ k` are equal on the lowest bit. This is the reason for the
structure of each PINI conversion between Boolean masking and arithmetic masking. This file has the
facts on words that the other files of this directory use.

A word is *even* if its lowest bit is zero. The even words are the words `w + w`.

## Main definitions

* `Masking.PINILimits.par v`: the lowest bit of the word `v`.
* `Masking.PINILimits.EvenInvariant f`: the number of sample points with `f r = u` depends only on
  the lowest bits of the entries of `u`.

## Main statements

* `Masking.PINILimits.par_add`, `Masking.PINILimits.par_xor`: the lowest bit of a sum and of a XOR.
* `Masking.PINILimits.exists_add_double_of_par_eq`, `Masking.PINILimits.exists_xor_double_of_par_eq`:
  two words with the same lowest bit differ by a word `w + w`.
* `Masking.PINILimits.card_filter_par`: for `1 ≤ k`, exactly `2 ^ (k - 1)` words have a given lowest bit.
* `Masking.PINILimits.EvenInvariant.dvd_card`: if a random tuple of `m` words is even-invariant, then
  `(2 ^ (k - 1)) ^ m` divides the size of the sample space.
-/

@[expose] public section

namespace Masking

namespace PINILimits

variable {k m : ℕ}

/-- The lowest bit of a word. For the width zero the value is `false`. -/
def par (v : BitVec k) : Bool := v.getLsbD 0

/-- The low bit of an XOR is the XOR of the low bits. -/
theorem par_xor (a b : BitVec k) : par (a ^^^ b) = (par a ^^ par b) := by
  simp [par]

/-- Addition has no incoming carry at bit zero. -/
theorem par_add (a b : BitVec k) : par (a + b) = (par a ^^ par b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [par]
  · simp [par, BitVec.getLsbD_add hk]

/-- Subtraction has no incoming borrow at bit zero. -/
theorem par_sub (a b : BitVec k) : par (a - b) = (par a ^^ par b) := by
  have h := par_add (a - b) b
  rw [sub_add_cancel] at h
  rw [h]
  cases par (a - b) <;> cases par b <;> rfl

/-- The zero word is even at every width. -/
theorem par_zero : par (0 : BitVec k) = false := by
  simp [par]

/-- A word `w + w` is even. -/
theorem par_double (w : BitVec k) : par (w + w) = false := by
  rw [par_add]
  simp

/-- For one or more bits, the XOR with the word 1 changes the lowest bit. -/
theorem par_xor_one (hk : 1 ≤ k) (v : BitVec k) : par (v ^^^ 1) = !par v := by
  have hk' : 0 < k := hk
  simp [par, hk']

/-- An even word is a word `w + w`. -/
theorem exists_double_of_par {d : BitVec k} (h : par d = false) : ∃ w : BitVec k, d = w + w := by
  refine ⟨d >>> 1, ?_⟩
  have h2 : d.toNat % 2 = 0 := by
    simp only [par, BitVec.getLsbD, Nat.testBit_zero] at h
    simpa using h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_one]
  have h' : d.toNat / 2 + d.toNat / 2 = d.toNat := by omega
  rw [h', Nat.mod_eq_of_lt d.isLt]

/-- Two words with the same lowest bit differ by the addition of a word `w + w`. -/
theorem exists_add_double_of_par_eq {v v' : BitVec k} (h : par v = par v') :
    ∃ w : BitVec k, v' = v + (w + w) := by
  obtain ⟨w, hw⟩ := exists_double_of_par (d := v' - v) (by rw [par_sub, h]; simp)
  exact ⟨w, by rw [← hw]; simp⟩

/-- Two words with the same lowest bit differ by the XOR with a word `w + w`. -/
theorem exists_xor_double_of_par_eq {v v' : BitVec k} (h : par v = par v') :
    ∃ w : BitVec k, v' = v ^^^ (w + w) := by
  obtain ⟨w, hw⟩ := exists_double_of_par (d := v ^^^ v') (by rw [par_xor, h]; simp)
  exact ⟨w, by rw [← hw, ← BitVec.xor_assoc]; simp⟩

/-- The number of the `k`-bit words is `2 ^ k`. -/
theorem card_word (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

/-- For one or more bits, exactly `2 ^ (k - 1)` words have a given lowest bit. -/
theorem card_filter_par (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun v : BitVec k => par v = b).card = 2 ^ (k - 1) := by
  have hsw : (Finset.univ.filter fun v : BitVec k => par v = b).card =
      (Finset.univ.filter fun v : BitVec k => par v = !b).card := by
    refine Finset.card_bij (fun v _ => v ^^^ 1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [par_xor_one hk, hv]
    · intro v _ v' _ h
      exact (BitVec.xor_left_inj 1).mp h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v ^^^ 1, ?_, by simp [BitVec.xor_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [par_xor_one hk, hv]
      simp
  have htot : (Finset.univ.filter fun v : BitVec k => par v = b).card +
      (Finset.univ.filter fun v : BitVec k => par v = !b).card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : (Finset.univ.filter fun v : BitVec k => par v = b) ∪
          (Finset.univ.filter fun v : BitVec k => par v = !b) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases par v <;> cases b <;> simp
      rw [hu, Finset.card_univ, card_word]
    · rw [Finset.disjoint_filter]
      intro v _ h h'
      rw [h] at h'
      cases b <;> simp at h'
  rw [← hsw] at htot
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  omega

/-- For the even words, the formula `2 ^ (k - 1)` is correct for each width. For the width zero the
subtraction of natural numbers gives `2 ^ 0 = 1`, and there is one word. -/
theorem card_even (k : ℕ) : Fintype.card {v : BitVec k // par v = false} = 2 ^ (k - 1) := by
  rw [Fintype.card_subtype]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · exact card_filter_par hk false

/-! ### Distributions that ignore the higher bits -/

section

variable {R : Type*} [Fintype R]

/-- The number of sample points with `f r = u` depends only on the lowest bits of the entries of `u`.
Conditional on any pattern of lowest bits of positive probability, the tuple is uniform among
the tuples with that pattern. -/
def EvenInvariant (f : R → Fin m → BitVec k) : Prop :=
  ∀ u u' : Fin m → BitVec k, (∀ i, par (u i) = par (u' i)) → count f u = count f u'

/-- Compare counts of all pairs with the same pattern of lowest bits. -/
instance EvenInvariant.decidable (f : R → Fin m → BitVec k) : Decidable (EvenInvariant f) := by
  unfold EvenInvariant
  infer_instance

/-- It is sufficient to examine a change of one entry. -/
theorem evenInvariant_of_update {f : R → Fin m → BitVec k}
    (h : ∀ (u : Fin m → BitVec k) (i : Fin m) (c : BitVec k), par c = par (u i) →
      count f (Function.update u i c) = count f u) : EvenInvariant f := by
  intro u u' hu
  have all (S : Finset (Fin m)) : count f (S.piecewise u' u) = count f u := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i S hi ih =>
      rw [Finset.piecewise_insert, h _ i (u' i) (by rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hu]),
        ih]
  rw [← all Finset.univ, Finset.piecewise_univ]

/-- If a random tuple of `m` words is even-invariant, then `(2 ^ (k - 1)) ^ m` divides the size of the
sample space. -/
theorem EvenInvariant.dvd_card {f : R → Fin m → BitVec k} (h : EvenInvariant f) :
    (2 ^ (k - 1)) ^ m ∣ Fintype.card R := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← sum_count f,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := fun u (i : Fin m) => par (u i))]
  refine Finset.dvd_sum fun p _ => ?_
  have hfib : (Finset.univ.filter fun u : Fin m → BitVec k => (fun i => par (u i)) = p) =
      Fintype.piFinset fun i => Finset.univ.filter fun v : BitVec k => par v = p i := by
    ext u
    simp [Fintype.mem_piFinset, funext_iff]
  have hcard : (Finset.univ.filter fun u : Fin m → BitVec k => (fun i => par (u i)) = p).card =
      (2 ^ (k - 1)) ^ m := by
    rw [hfib, Fintype.card_piFinset]
    simp [card_filter_par hk]
  rcases (Finset.univ.filter fun u : Fin m → BitVec k => (fun i => par (u i)) = p).eq_empty_or_nonempty
    with he | ⟨u₀, hu₀⟩
  · rw [he, Finset.sum_empty]
    exact dvd_zero _
  · rw [Finset.sum_congr rfl (g := fun _ => count f u₀) fun u hu => ?_, Finset.sum_const, hcard,
      smul_eq_mul]
    · exact Dvd.intro _ rfl
    · apply h
      intro i
      rw [Finset.mem_filter] at hu hu₀
      exact (congrFun hu.2 i).trans (congrFun hu₀.2 i).symm

end

end PINILimits

end Masking
