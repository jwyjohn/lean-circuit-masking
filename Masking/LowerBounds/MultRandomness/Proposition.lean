/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Condition
public import Mathlib.Algebra.Field.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lower bound of Belaïd et al. on the randomness of a multiplication gadget

This file proves Proposition 5.6 of Belaïd et al. (CRYPTO 2017) with the proof of the paper.
A `d`-non-interfering multiplication gadget with `d + 1` shares that satisfies Condition 5.2 uses
more than `⌊(d - 1) / 2⌋` random field elements.

## The proof

1. Divide the output shares into two halves. Fix the randomness to the value 0. For the sum of each
   half, take the matrix of the mixed differences at zero (`mixedCoeff`).
2. The gadget is correct. Thus the two matrices add up to the all-ones matrix
   (`mixedCoeff_add_compl`).
3. Lemma 5.5: one of the two matrices has no zero row, or it has no zero column.
4. Assume that the gadget has at most `⌊(d - 1) / 2⌋` random values. The adversary probes all the
   random values and one half. These are at most `d` probes. The simulator does not get one share
   of `a` and one share of `b`. The probes include each random value. Thus, for each fixed value of
   the randomness, the sum of the half does not depend on these two shares
   (`wire_eq_of_simulatable`). Thus the matrix has a zero row and a zero column
   (`exists_zero_row_and_col`). This is true for each half. This is a contradiction to step 3.

The paper gives the matrices with Condition 5.2. The proof here computes the mixed differences from
values of the output shares. They are the matrices of the paper if Condition 5.2 holds
(`mixedCoeff_eq`). The proof does not use Condition 5.2.

## Main statements

* `Masking.MultRandomness.half_le_of_randomOnWires`: the bound without Condition 5.2.
* `Masking.MultRandomness.proposition_5_6`: the proposition of the paper.

The file `Masking.LowerBounds.MultRandomness.Linear` proves a stronger bound with a different
proof.

## References

* S. Belaïd, F. Benhamouda, A. Passelègue, E. Prouff, A. Thillard, D. Vergnaud,
  *Private Multiplication over Finite Fields*, CRYPTO 2017.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

open Matrix

section

variable {n nO m : ℕ} {F W : Type*} [CommRing F] [Fintype F] [DecidableEq F]

/-- The sum of the output shares in `H`, for a fixed value of the randomness. -/
def partialOutput (G : Gadget (Fin 2) (Fin 1) n nO F (Fin m → F) W) (H : Finset (Fin nO))
    (r : Fin m → F) (a b : Fin n → F) : F :=
  ∑ j ∈ H, G.wire (G.out 0 j) ![a, b] r

/-- If the adversary probes all the random values and the output shares in `H`, then the sum of
these output shares does not depend on a share that the simulator does not get. -/
theorem partialOutput_eq {G : Gadget (Fin 2) (Fin 1) n nO F (Fin m → F) W}
    {P : Finset W} (hP : ∀ q, ∃ w ∈ P, ∀ x r, G.wire w x r = r q) {H : Finset (Fin nO)}
    (hH : ∀ j ∈ H, G.out 0 j ∈ P) {S : Fin 2 → Finset (Fin n)} (hs : Simulatable (G.obs P) S)
    {a a' b b' : Fin n → F} (ha : ∀ i ∈ S 0, a i = a' i) (hb : ∀ i ∈ S 1, b i = b' i)
    (r : Fin m → F) : partialOutput G H r a b = partialOutput G H r a' b' := by
  refine Finset.sum_congr rfl fun j hj => wire_eq_of_simulatable hP hs ?_ r (hH j hj)
  intro i
  fin_cases i
  · exact ha
  · exact hb

omit [Fintype F] [DecidableEq F] in
/-- Assume that `f` has equal values at the unit vector `i` and at zero in the first argument, for
each second argument `b`. Then row `i` of the mixed differences is zero. The proposition uses this
statement for a share `i` that the simulator does not get. There, `partialOutput_eq` gives the
equality for each fixed value of the randomness. -/
theorem row_eq_zero {f : (Fin n → F) → (Fin n → F) → F} {i : Fin n}
    (h : ∀ b, f (Pi.single i 1) b = f 0 b) : mixedCoeff f i = 0 := by
  funext j
  change f _ _ - f _ _ - f _ _ + f _ _ = 0
  rw [h, h]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Assume that `f` has equal values at the unit vector `j` and at zero in the second argument, for
each first argument `a`. Then column `j` of the mixed differences is zero. The proposition uses this
statement for a share `j` that the simulator does not get. -/
theorem col_eq_zero {f : (Fin n → F) → (Fin n → F) → F} {j : Fin n}
    (h : ∀ a, f a (Pi.single j 1) = f a 0) : (mixedCoeff f)ᵀ j = 0 := by
  funext i
  change f _ _ - f _ _ - f _ _ + f _ _ = 0
  rw [h, h]
  ring

/-- Step 4 of the proof. If all the random values and the output shares in `H` are at most `d`
probes, then the matrix of the sum has a zero row and a zero column. -/
theorem exists_zero_row_and_col {d : ℕ} {G : Gadget (Fin 2) (Fin 1) n nO F (Fin m → F) W}
    (hrand : RandomOnWires G) (hni : IsLooseNI G d) (hn : d < n) {H : Finset (Fin nO)}
    (hH : m + H.card ≤ d) (r : Fin m → F) :
    (∃ i, mixedCoeff (partialOutput G H r) i = 0) ∧
      ∃ j, (mixedCoeff (partialOutput G H r))ᵀ j = 0 := by
  classical
  choose w hw using hrand
  let P : Finset W := Finset.univ.image w ∪ H.image (G.out 0)
  have hcard : P.card ≤ d := by
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    simpa using hH
  obtain ⟨S, hS, hs⟩ := hni P hcard
  have hP : ∀ q, ∃ v ∈ P, ∀ x r, G.wire v x r = r q := fun q =>
    ⟨w q, Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ q)), hw q⟩
  have hout : ∀ j ∈ H, G.out 0 j ∈ P := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  have single {u : Fin 2} {i : Fin n} (hi : i ∉ S u) :
      ∀ l ∈ S u, (Pi.single i 1 : Fin n → F) l = (0 : Fin n → F) l := by
    intro l hl
    have hne : l ≠ i := fun e => hi (e ▸ hl)
    exact Pi.single_eq_of_ne hne 1
  obtain ⟨i, hi⟩ := exists_notMem_of_card_lt ((hS 0).trans_lt hn)
  obtain ⟨j, hj⟩ := exists_notMem_of_card_lt ((hS 1).trans_lt hn)
  exact ⟨⟨i, row_eq_zero fun b => partialOutput_eq hP hout hs (single hi) (fun _ _ => rfl) r⟩,
    ⟨j, col_eq_zero fun a => partialOutput_eq hP hout hs (fun _ _ => rfl) (single hj) r⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- Step 2 of the proof. The gadget is correct. Thus the matrices of the two halves add up to the
all-ones matrix. -/
theorem mixedCoeff_add_compl {G : Gadget (Fin 2) (Fin 1) n nO F (Fin m → F) W}
    (hmul : Implements G (addEncoding n F) (addEncoding nO F) (fun s _ => s 0 * s 1))
    (H : Finset (Fin nO)) (r : Fin m → F) :
    mixedCoeff (partialOutput G H r) + mixedCoeff (partialOutput G Hᶜ r) =
      Matrix.of fun _ _ => 1 := by
  have h (a b : Fin n → F) :
      partialOutput G H r a b + partialOutput G Hᶜ r a b = (∑ i, a i) * ∑ i, b i :=
    (Finset.sum_add_sum_compl H _).trans (hmul ![a, b] r 0)
  ext i j
  have h11 := h (Pi.single i 1) (Pi.single j 1)
  have h10 := h (Pi.single i 1) 0
  have h01 := h 0 (Pi.single j 1)
  have h00 := h 0 0
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply,
    Finset.sum_const_zero, mul_one, mul_zero] at h11 h10 h01 h00
  simp only [mixedCoeff, Matrix.add_apply, Matrix.of_apply]
  linear_combination h11 - h10 - h01 + h00

end

/-- The conclusion of Proposition 5.6 without Condition 5.2.

Let `G` be a multiplication gadget over a nontrivial finite commutative ring with `d + 1` shares for
each input and for the output. The randomness of `G` is a uniform element of `Fin m → F`. If `G` is
`d`-non-interfering (`IsLooseNI`) and each random value is on a wire, then `⌈d / 2⌉ ≤ m`.
The natural number `(d + 1) / 2` is `⌈d / 2⌉`.

The proof is the proof of the paper with one change. The paper reads the matrix of the sum of some
output shares from Condition 5.2. This proof uses the mixed differences `mixedCoeff`. They have a
value for each function `f`, also if `f` is not biaffine. -/
theorem half_le_of_randomOnWires {d m : ℕ} {F W : Type*} [CommRing F] [Nontrivial F] [Fintype F]
    [DecidableEq F]
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W} (hrand : RandomOnWires G)
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsLooseNI G d) : (d + 1) / 2 ≤ m := by
  by_contra hm
  let H : Finset (Fin (d + 1)) := Finset.Iic ⟨d / 2, by omega⟩
  have h1 : H.card = d / 2 + 1 := Fin.card_Iic _
  have h2 : Hᶜ.card = d + 1 - (d / 2 + 1) := by rw [Finset.card_compl, h1, Fintype.card_fin]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    exists_zero_row_and_col hrand hni (Nat.lt_succ_self d) (H := H) (by omega) 0
  obtain ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ :=
    exists_zero_row_and_col hrand hni (Nat.lt_succ_self d) (H := Hᶜ) (by omega) 0
  rcases lemma_5_5 (mixedCoeff_add_compl hmul H 0) with (h | h) | (h | h)
  · exact h j hj
  · exact h i hi
  · exact h j' hj'
  · exact h i' hi'

/-- Proposition 5.6 of Belaïd et al. (CRYPTO 2017).

Let `G` be a multiplication gadget over a finite field with `d + 1` shares for each input and for
the output. If `G` is `d`-non-interfering and satisfies Condition 5.2, then `G` uses at least
`⌈d / 2⌉` random field elements.

The hypothesis `hrand` says that the adversary can probe the random values. The circuits of the
paper have this property. The hypothesis on Condition 5.2 is a part of the statement of the paper.
The proof does not use it: see `half_le_of_randomOnWires`. -/
theorem proposition_5_6 {d m : ℕ} {F W : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W} (hrand : RandomOnWires G)
    (_hcond : HasBiaffineOutputs G)
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsLooseNI G d) : (d + 1) / 2 ≤ m :=
  half_le_of_randomOnWires hrand hmul hni

end MultRandomness

end Masking
