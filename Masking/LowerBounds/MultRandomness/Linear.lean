/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Condition
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A non-interfering multiplication gadget of order `d` uses at least `d` random elements

This file proves the bound `d ≤ m` for each `d`-non-interfering multiplication gadget over a
nontrivial finite commutative ring with `d + 1` shares for each input and for the output. The number
`m` is the number of the uniform random elements: the sample space is `Fin m → F`.
The bound of Belaïd et al. (CRYPTO 2017, Proposition 5.6) is `⌈d / 2⌉ ≤ m`.

The proof is a derivation of this project. It is not from the paper.
The theorem has fewer hypotheses than Proposition 5.6:

* It does not use Condition 5.2 on the output shares.
* It does not use probes on the random values. It uses probes on the output shares only.

The general form is for a finite abelian group `V` and a function `mul : V → V → V`.
It has these hypotheses:

* `mul 0 β = 0` for each `β`, and `mul α 0 = 0` for each `α`. The equation `mul 0 0 = 0` is not
  sufficient: the addition has this property, and the share-wise addition uses no randomness.
* Each element of `V` is a value of `mul`.
* For each input and each value of the randomness, the sum of the `d + 1` shares of the selected
  output is `mul` of the two secrets.
* The number of shares of each input is larger than `d`.
* The gadget is `d`-non-interfering in the sense of `IsLooseNI`.

## The proof

Fix an input `x` and an output share `s`. Let `c j` be the output shares for the input `x`.

1. Take an output share `t ≠ s`. The output shares without `t` are `d` probes. Their simulator does
   not get some share `i` of the first input. Change only this share, by `α`. The simulation gives a
   permutation `e` of the randomness: the observed shares for the old input and the randomness `r`
   are equal to the observed shares for the new input and the randomness `e r`.
2. The gadget is correct. Thus, for the pair `r` and `e r`, the change of the secret product goes to
   the share `t` (`exists_equiv_of_simulatable`). The shares for one fixed value of the randomness
   have no such relation.
3. The output shares without `s` are `d` probes also. Their simulator does not get some share `l` of
   the second input. A change of only this share, by `β`, gives a permutation of the randomness that
   keeps all output shares but `s`.
4. Use these steps on the path `(0, 0) → (0, β) → (α, β) → (α, 0) → (0, 0)` of the two changes.
   The path ends at the input `x`. The composition of the four permutations adds the mixed difference
   of `mul` to the share `t`. It keeps each other share but `s`.
5. For a multiplication, each element is a mixed difference. Thus the output shares without `s` are
   uniform on `V ^ d`. The number `|V| ^ d` divides the number of the values of the randomness.

## Main statements

* `Masking.MultRandomness.isUniform_of_coordinate_shifts`: a random vector is uniform if each
  change of one coordinate keeps its distribution.
* `Masking.MultRandomness.outputs_isUniform_at`: the steps 1 to 5 for one input and one omitted
  output share.
* `Masking.MultRandomness.isUniform_outputs_of_isLooseNI`: for a multiplication gadget over a finite
  commutative ring, each set of `d` output shares is uniform for each fixed input.
* `Masking.MultRandomness.card_pow_dvd_card_of_isLooseNI`: `|V| ^ d` divides the size of the sample
  space.
* `Masking.MultRandomness.le_randomness_of_isLooseNI`: `d ≤ m` for `m` random elements.
* `Masking.MultRandomness.le_randomness_of_isNI`: the bound for a gadget over a finite commutative
  ring, for the notion `Masking.IsNI`.

## Implementation notes

The sample space can be empty in `card_pow_dvd_card_of_isLooseNI`. Then each count is zero, and the
statement is `|V| ^ d ∣ 0`. The interpretation as a probability needs a sample space that is not
empty. The type `Fin m → V` has an element for each `m` if `V` has an element. For `m = 0` it has
exactly one element.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

/-! ### A criterion for uniform vectors -/

section Uniform

variable {R V : Type*} [Fintype R] [AddCommGroup V] [Fintype V] [DecidableEq V] {d : ℕ}

/-- A random vector is uniform if, for each coordinate `t` and each `γ`, a bijection of the sample
space adds `γ` to the coordinate `t` and keeps the other coordinates. -/
theorem isUniform_of_coordinate_shifts {f : R → Fin d → V}
    (h : ∀ (t : Fin d) (γ : V), ∃ e : R ≃ R, ∀ r, f (e r) = f r + Pi.single t γ) :
    IsUniform f := by
  classical
  have shift (t : Fin d) (γ : V) (v : Fin d → V) : count f (v + Pi.single t γ) = count f v := by
    obtain ⟨e, he⟩ := h t γ
    rw [← count_comp_equiv e f]
    unfold count
    congr 1
    ext r
    simp [he]
  have key (s : Finset (Fin d)) :
      ∀ v w : Fin d → V, (∀ i, i ∉ s → v i = w i) → count f v = count f w := by
    induction s using Finset.induction_on with
    | empty => exact fun v w hvw => by rw [funext fun i => hvw i (Finset.notMem_empty i)]
    | insert t s _ ih =>
      intro v w hvw
      rw [← shift t (w t - v t) v]
      refine ih _ _ fun i hi => ?_
      by_cases hit : i = t
      · subst hit
        simp
      · simpa [hit] using hvw i (by simp [hit, hi])
  have const (v w : Fin d → V) : count f v = count f w :=
    key Finset.univ v w fun i hi => absurd (Finset.mem_univ i) hi
  intro v
  rw [← sum_count f, Finset.sum_congr rfl fun w _ => const w v]
  simp [Nat.mul_comm]

end Uniform

/-! ### The output shares of a multiplication -/

section Outputs

variable {R V : Type*} [Fintype R] [AddCommGroup V] [DecidableEq V] {d n : ℕ}

/-- The input `x` with two changes: `α` is added to share `i` of the first input, and `β` is added
to share `l` of the second input. -/
def shiftShares (x : Fin 2 → Fin n → V) (i l : Fin n) (α β : V) : Fin 2 → Fin n → V :=
  ![x 0 + Pi.single i α, x 1 + Pi.single l β]

variable {c : (Fin 2 → Fin n → V) → R → Fin (d + 1) → V} {mul : V → V → V}

/-- A change of the input that the simulator of all output shares but share `t` does not see.
There is a permutation `e` of the randomness with this property: the output shares for `x'` and
`e r` are equal to the output shares for `x` and `r`, but the change of the secret product is added
to share `t`. The statement compares `r` with `e r`. It does not compare the output shares for one
fixed value of the randomness. -/
theorem exists_equiv_of_simulatable (hsum : ∀ x r, ∑ j, c x r j = mul (∑ i, x 0 i) (∑ i, x 1 i))
    {t : Fin (d + 1)} {S : Fin 2 → Finset (Fin n)}
    (hs : Simulatable (fun x r (j : {j // j ≠ t}) => c x r j) S) {x x' : Fin 2 → Fin n → V}
    (hx : AgreeOn S x x') :
    ∃ e : R ≃ R, ∀ r, c x' (e r) = c x r +
      Pi.single t (mul (∑ i, x' 0 i) (∑ i, x' 1 i) - mul (∑ i, x 0 i) (∑ i, x 1 i)) := by
  obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
  refine ⟨e, fun r => ?_⟩
  have hother (j : Fin (d + 1)) (hj : j ≠ t) : c x' (e r) j = c x r j :=
    congrFun (he r) ⟨j, hj⟩
  funext j
  by_cases hj : j = t
  · subst hj
    have h1 := hsum x r
    have h2 := hsum x' (e r)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1 h2
    rw [Finset.sum_congr rfl fun l hl => hother l (Finset.ne_of_mem_erase hl)] at h2
    rw [← h1, ← h2, Pi.add_apply, Pi.single_eq_same]
    abel
  · rw [hother j hj, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]

/-- The main step. Fix an input `x` and an output share `s`. Assume:

* for each input and each value of the randomness, the sum of the output shares is `mul` of the two
  secrets (`hsum`);
* for each `t`, the output shares without share `t` are simulatable from a proper subset of the
  shares of each input (`hsim`);
* each element of `V` is a mixed difference of `mul` at the secrets of `x` (`hdiff`).

Then the `d` output shares without share `s` are jointly uniform on `V ^ d` for the input `x`. -/
theorem outputs_isUniform_at [Fintype V] (x : Fin 2 → Fin n → V) (s : Fin (d + 1))
    (hdiff : ∀ γ, ∃ α β, mul (∑ i, x 0 i + α) (∑ i, x 1 i + β) - mul (∑ i, x 0 i) (∑ i, x 1 i + β)
      - mul (∑ i, x 0 i + α) (∑ i, x 1 i) + mul (∑ i, x 0 i) (∑ i, x 1 i) = γ)
    (hsum : ∀ x r, ∑ j, c x r j = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hsim : ∀ t : Fin (d + 1), ∃ S : Fin 2 → Finset (Fin n), (∀ u, (S u).card < n) ∧
      Simulatable (fun x r (j : {j // j ≠ t}) => c x r j) S) :
    IsUniform (fun r (j : Fin d) => c x r (s.succAbove j)) := by
  apply isUniform_of_coordinate_shifts
  intro t γ
  obtain ⟨α, β, rfl⟩ := hdiff γ
  obtain ⟨S, hS, hs⟩ := hsim (s.succAbove t)
  obtain ⟨T, hT, ht⟩ := hsim s
  obtain ⟨i, hi⟩ := exists_notMem_of_card_lt (hS 0)
  obtain ⟨l, hl⟩ := exists_notMem_of_card_lt (hT 1)
  have single {U : Finset (Fin n)} {a : Fin n} (ha : a ∉ U) (γ₁ γ₂ : V) :
      ∀ j ∈ U, (Pi.single a γ₁ : Fin n → V) j = (Pi.single a γ₂ : Fin n → V) j := by
    intro j hj
    have hne : j ≠ a := fun e => ha (e ▸ hj)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
  have agreeS (β' α₁ α₂ : V) : AgreeOn S (shiftShares x i l α₁ β') (shiftShares x i l α₂ β') := by
    intro u j hj
    fin_cases u
    · exact congrArg (x 0 j + ·) (single hi α₁ α₂ j hj)
    · rfl
  have agreeT (α' β₁ β₂ : V) : AgreeOn T (shiftShares x i l α' β₁) (shiftShares x i l α' β₂) := by
    intro u j hj
    fin_cases u
    · rfl
    · exact congrArg (x 1 j + ·) (single hl β₁ β₂ j hj)
  have sum0 (α' β' : V) : ∑ j, shiftShares x i l α' β' 0 j = ∑ j, x 0 j + α' := by
    simp [shiftShares, Finset.sum_add_distrib]
  have sum1 (α' β' : V) : ∑ j, shiftShares x i l α' β' 1 j = ∑ j, x 1 j + β' := by
    simp [shiftShares, Finset.sum_add_distrib]
  have zero : shiftShares x i l 0 0 = x := by
    funext u
    fin_cases u <;> simp [shiftShares]
  -- The path is `(0, 0) → (0, β) → (α, β) → (α, 0) → (0, 0)`.
  obtain ⟨e₁, h₁⟩ := exists_equiv_of_simulatable hsum ht (agreeT 0 0 β)
  obtain ⟨e₂, h₂⟩ := exists_equiv_of_simulatable hsum hs (agreeS β 0 α)
  obtain ⟨e₃, h₃⟩ := exists_equiv_of_simulatable hsum ht (agreeT α β 0)
  obtain ⟨e₄, h₄⟩ := exists_equiv_of_simulatable hsum hs (agreeS 0 α 0)
  simp only [sum0, sum1, add_zero, zero] at h₁ h₂ h₃ h₄
  refine ⟨((e₁.trans e₂).trans e₃).trans e₄, fun r => ?_⟩
  funext j
  have hs' : s.succAbove j ≠ s := Fin.succAbove_ne s j
  change c x (e₄ (e₃ (e₂ (e₁ r)))) (s.succAbove j) = c x r (s.succAbove j) + _
  rw [h₄, Pi.add_apply, h₃, Pi.add_apply, Pi.single_eq_of_ne hs', h₂, Pi.add_apply, h₁,
    Pi.add_apply, Pi.single_eq_of_ne hs']
  by_cases hj : j = t
  · subst hj
    simp only [Pi.single_eq_same]
    abel
  · have hne : s.succAbove j ≠ s.succAbove t := fun e => hj (Fin.succAbove_right_injective e)
    simp only [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne, add_zero]

/-- The main step for the zero sharings. Assume:

* `mul 0 β = 0` for each `β`, `mul α 0 = 0` for each `α`, and each element of `V` is a value of
  `mul`;
* for each input and each value of the randomness, the sum of the output shares is `mul` of the two
  secrets;
* for each `t`, the output shares without share `t` are simulatable from a proper subset of the
  shares of each input.

Then the output shares `1, …, d` are jointly uniform on `V ^ d` if each input share is zero.
The statement does not include the output share `0`. The correctness gives this share from the other
output shares. -/
theorem outputs_isUniform [Fintype V] (hzero_mul : ∀ β, mul 0 β = 0)
    (hmul_zero : ∀ α, mul α 0 = 0) (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, c x r j = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hsim : ∀ t : Fin (d + 1), ∃ S : Fin 2 → Finset (Fin n), (∀ u, (S u).card < n) ∧
      Simulatable (fun x r (j : {j // j ≠ t}) => c x r j) S) :
    IsUniform (fun r (j : Fin d) => c 0 r j.succ) := by
  have h := outputs_isUniform_at (mul := mul) 0 0 (fun γ => by
    obtain ⟨α, β, h⟩ := hsurj γ
    exact ⟨α, β, by simp [hzero_mul, hmul_zero, h]⟩) hsum hsim
  simpa only [Fin.succAbove_zero] using h

end Outputs

/-! ### The lower bound for gadgets -/

section Omit

variable {R V W : Type*} [Fintype R] {κ : Type*} {d nI : ℕ}

/-- In a `d`-non-interfering gadget, the output shares without share `t` are simulatable from a
proper subset of the shares of each input. The gadget has `d + 1` shares for the output `k` and more
than `d` shares for each input. -/
theorem simulatable_outputs_ne [DecidableEq V] (G : Gadget (Fin 2) κ nI (d + 1) V R W) (k : κ)
    (hd : d < nI) (hni : IsLooseNI G d) (t : Fin (d + 1)) :
    ∃ S : Fin 2 → Finset (Fin nI), (∀ u, (S u).card < nI) ∧
      Simulatable (fun x r (j : {j // j ≠ t}) => G.output x r k j) S := by
  classical
  let P : Finset W := (Finset.univ.erase t).image (G.out k)
  have hP : P.card ≤ d := Finset.card_image_le.trans (by simp)
  obtain ⟨S, hS, hs⟩ := hni P hP
  refine ⟨S, fun u => (hS u).trans_lt hd, ?_⟩
  exact hs.comp fun o (j : {j // j ≠ t}) => o ⟨G.out k j, Finset.mem_image_of_mem _
    (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)⟩

end Omit

section Bound

variable {R V W : Type*} [Fintype R] [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {κ : Type*} {d nI : ℕ} {mul : V → V → V}

/-- Let `V` be a finite abelian group, and let `mul : V → V → V` be a function with `mul 0 β = 0`
for each `β` and `mul α 0 = 0` for each `α`, such that each element of `V` is a value of `mul`.
Let `G` be a gadget with more than `d` shares for each input and with `d + 1` shares for the output
`k`. Assume that, for each input and each value of the randomness, the sum of the shares of the
output `k` is `mul` of the two secrets. If `G` is `d`-non-interfering (`IsLooseNI`), then `|V| ^ d`
divides the size of the sample space. If the sample space is empty, then the statement is
`|V| ^ d ∣ 0`. -/
theorem card_pow_dvd_card_of_isLooseNI (G : Gadget (Fin 2) κ nI (d + 1) V R W) (k : κ)
    (hd : d < nI) (hzero_mul : ∀ β, mul 0 β = 0) (hmul_zero : ∀ α, mul α 0 = 0)
    (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, G.wire (G.out k j) x r = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hni : IsLooseNI G d) : Fintype.card V ^ d ∣ Fintype.card R := by
  have h := outputs_isUniform (c := fun x r => G.output x r k) hzero_mul hmul_zero hsurj hsum
    (simulatable_outputs_ne G k hd hni) 0
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact ⟨_, (Nat.mul_comm _ _).trans h |>.symm⟩

/-- The bound `d ≤ m` for a gadget with `m` uniform random elements of `V`.
The hypotheses are the hypotheses of `card_pow_dvd_card_of_isLooseNI` for the sample space
`Fin m → V`. The group `V` must have two or more elements. -/
theorem le_randomness_of_isLooseNI [Nontrivial V] {m : ℕ}
    (G : Gadget (Fin 2) κ nI (d + 1) V (Fin m → V) W) (k : κ)
    (hd : d < nI) (hzero_mul : ∀ β, mul 0 β = 0) (hmul_zero : ∀ α, mul α 0 = 0)
    (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, G.wire (G.out k j) x r = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hni : IsLooseNI G d) : d ≤ m := by
  have h := card_pow_dvd_card_of_isLooseNI G k hd hzero_mul hmul_zero hsurj hsum hni
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_dvd_pow_iff_le_right Fintype.one_lt_card).mp h

/-- Let `G` be a multiplication gadget over a finite commutative ring with `d + 1` shares for each
input and for the output. If `G` is `d`-non-interfering, then, for each fixed input `x` and each
output share `s`, the `d` output shares without share `s` are jointly uniform on `F ^ d`. -/
theorem isUniform_outputs_of_isLooseNI {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F R W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsLooseNI G d) (x : Fin 2 → Fin (d + 1) → F) (s : Fin (d + 1)) :
    IsUniform (fun r (j : Fin d) => G.output x r 0 (s.succAbove j)) :=
  outputs_isUniform_at (c := fun x r => G.output x r 0) (mul := (· * ·)) x s
    (fun γ => ⟨γ, 1, by ring⟩) (fun x r => hmul x r 0)
    (simulatable_outputs_ne G 0 (Nat.lt_succ_self d) hni)

/-- Let `G` be a multiplication gadget over a nontrivial finite commutative ring, for example a
finite field, with `d + 1` shares for each input and for the output. The randomness of `G` is a
uniform element of `Fin m → F`. If `G` is `d`-non-interfering, then `d ≤ m`.

The theorem has no condition on the form of the output shares. It does not need probes on the random
values: a random value is not necessarily on a wire. It gives more than Proposition 5.6 of
Belaïd et al. (CRYPTO 2017). -/
theorem le_randomness_of_isNI {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {m : ℕ} {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsNI G d) : d ≤ m :=
  le_randomness_of_isLooseNI G 0 (Nat.lt_succ_self d) zero_mul mul_zero
    (fun γ => ⟨γ, 1, mul_one γ⟩) (fun x r => hmul x r 0) (isLooseNI_of_isNI hni)

end Bound

end MultRandomness

end Masking
