/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Condition
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel

/-!
# A non-interfering multiplication gadget of order `d` uses at least `d` random elements

This file proves the bound `d ≤ m` for each `d`-non-interfering multiplication gadget with `d + 1`
output shares and `m` random elements. The bound of Belaïd et al. (CRYPTO 2017, Proposition 5.6)
is `⌈d / 2⌉ ≤ m`.

The proof is a derivation of this project. It is not from the paper.
The theorem has fewer hypotheses than Proposition 5.6:

* It does not use Condition 5.2 on the output shares.
* It does not use probes on the random values. It uses probes on the output shares only.
* It uses a finite additive group with a product `mul`. A field is not necessary. The product must
  be zero if one factor is zero, and it must have each group element as a value.

## The proof

Let `c 0, …, c d` be the output shares for the zero sharings of the two inputs.

1. Take an output share `t`. The other output shares are `d` probes. Their simulator does not get
   some share `i` of the first input. Change only this share, from 0 to `α`. The distribution of
   the other output shares stays the same.
2. Take the output share `0`. The other output shares are `d` probes. Their simulator does not get
   some share `l` of the second input. Change only this share, from 0 to `β`. The distribution of
   the output shares `1, …, d` stays the same.
3. The gadget is correct. Thus the output share `t` is the secret product minus the sum of the
   other output shares. If the secret product changes from 0 to `mul α β` and the other output
   shares do not change, then the output share `t` changes by `mul α β`.
4. The steps 1 to 3 give this result for each `t ≠ 0`: the distribution of `(c 1, …, c d)` does not
   change when the coordinate `t` changes by `mul α β`. The value `mul α β` is arbitrary.
5. Thus `(c 1, …, c d)` is uniform. The number of its values is `|V| ^ d`. This number divides the
   number of the values of the randomness.

## Main statements

* `Masking.MultRandomness.isUniform_of_coordinate_shifts`: a random vector is uniform if each
  change of one coordinate keeps its distribution.
* `Masking.MultRandomness.outputs_isUniform`: `d` output shares are uniform for the zero sharings.
* `Masking.MultRandomness.card_pow_dvd_card_of_isLooseNI`: `|V| ^ d` divides the size of the sample
  space.
* `Masking.MultRandomness.le_randomness_of_isLooseNI`: `d ≤ m` for `m` random elements.
* `Masking.MultRandomness.le_randomness_of_isNI`: the bound for a gadget over a finite commutative
  ring, for the notion `Masking.IsNI`.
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

/-- The two input sharings that have the value `α` at share `i` of the first input, the value `β`
at share `l` of the second input, and the value 0 at each other share. -/
def twoShares (i l : Fin n) (α β : V) : Fin 2 → Fin n → V :=
  ![Pi.single i α, Pi.single l β]

variable {c : (Fin 2 → Fin n → V) → R → Fin (d + 1) → V} {mul : V → V → V}

/-- A change of the secret product, with a simulation of all output shares but share `t`:
a bijection of the randomness keeps the other output shares, and it adds the change of the product
to share `t`. -/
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

/-- The main step. Assume that each set of `d` output shares is simulatable from a proper subset of
the shares of each input. Then the output shares `1, …, d` are uniform for the zero sharings. -/
theorem outputs_isUniform [Fintype V] (hzero_mul : ∀ β, mul 0 β = 0)
    (hmul_zero : ∀ α, mul α 0 = 0) (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, c x r j = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hsim : ∀ t : Fin (d + 1), ∃ S : Fin 2 → Finset (Fin n), (∀ u, (S u).card < n) ∧
      Simulatable (fun x r (j : {j // j ≠ t}) => c x r j) S) :
    IsUniform (fun r (j : Fin d) => c 0 r j.succ) := by
  have free {S : Finset (Fin n)} (h : S.card < n) : ∃ i, i ∉ S := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin n)).card by simpa using h)
    exact ⟨i, hi⟩
  apply isUniform_of_coordinate_shifts
  intro t γ
  obtain ⟨α, β, rfl⟩ := hsurj γ
  obtain ⟨S, hS, hs⟩ := hsim t.succ
  obtain ⟨T, hT, ht⟩ := hsim 0
  obtain ⟨i, hi⟩ := free (hS 0)
  obtain ⟨l, hl⟩ := free (hT 1)
  have agreeS (β' α₁ α₂ : V) : AgreeOn S (twoShares i l α₁ β') (twoShares i l α₂ β') := by
    intro u j hj
    fin_cases u
    · have hne : j ≠ i := fun e => hi (e ▸ hj)
      change (Pi.single i α₁ : Fin n → V) j = (Pi.single i α₂ : Fin n → V) j
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
    · rfl
  have agreeT (α' β₁ β₂ : V) : AgreeOn T (twoShares i l α' β₁) (twoShares i l α' β₂) := by
    intro u j hj
    fin_cases u
    · rfl
    · have hne : j ≠ l := fun e => hl (e ▸ hj)
      change (Pi.single l β₁ : Fin n → V) j = (Pi.single l β₂ : Fin n → V) j
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
  have sum0 (α' β' : V) : ∑ j, twoShares i l α' β' 0 j = α' := by simp [twoShares]
  have sum1 (α' β' : V) : ∑ j, twoShares i l α' β' 1 j = β' := by simp [twoShares]
  have zero : (twoShares i l 0 0 : Fin 2 → Fin n → V) = 0 := by
    funext u
    fin_cases u <;> simp [twoShares]
  -- The path is `(0, 0) → (0, β) → (α, β) → (α, 0) → (0, 0)`.
  obtain ⟨e₁, h₁⟩ := exists_equiv_of_simulatable hsum ht (agreeT 0 0 β)
  obtain ⟨e₂, h₂⟩ := exists_equiv_of_simulatable hsum hs (agreeS β 0 α)
  obtain ⟨e₃, h₃⟩ := exists_equiv_of_simulatable hsum ht (agreeT α β 0)
  obtain ⟨e₄, h₄⟩ := exists_equiv_of_simulatable hsum hs (agreeS 0 α 0)
  simp only [sum0, sum1, hzero_mul, hmul_zero, sub_zero, zero_sub, Pi.single_zero, add_zero]
    at h₁ h₂ h₃ h₄
  refine ⟨((e₁.trans e₂).trans e₃).trans e₄, fun r => ?_⟩
  funext j
  change c 0 (e₄ (e₃ (e₂ (e₁ r)))) j.succ = c 0 r j.succ + (Pi.single t (mul α β) : Fin d → V) j
  rw [← zero, h₄, h₃, Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero, h₂, h₁,
    Pi.add_apply]
  congr 1
  by_cases hj : j = t
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun e => hj (Fin.succ_injective _ e)]

end Outputs

/-! ### The lower bound for gadgets -/

section Bound

variable {R V W : Type*} [Fintype R] [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {κ : Type*} {d nI : ℕ} {mul : V → V → V}

/-- Let `G` be a gadget with `d + 1` shares for the output `k`. Assume that the output `k` is a
product `mul` of the two secrets for additive sharings, and that `G` is `d`-non-interfering (in the
sense of the paper of Belaïd et al.). Then `|V| ^ d` divides the size of the sample space. -/
theorem card_pow_dvd_card_of_isLooseNI (G : Gadget (Fin 2) κ nI (d + 1) V R W) (k : κ)
    (hd : d < nI) (hzero_mul : ∀ β, mul 0 β = 0) (hmul_zero : ∀ α, mul α 0 = 0)
    (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, G.wire (G.out k j) x r = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hni : IsLooseNI G d) : Fintype.card V ^ d ∣ Fintype.card R := by
  classical
  have hsim (t : Fin (d + 1)) : ∃ S : Fin 2 → Finset (Fin nI), (∀ u, (S u).card < nI) ∧
      Simulatable (fun x r (j : {j // j ≠ t}) => G.output x r k j) S := by
    let P : Finset W := (Finset.univ.erase t).image (G.out k)
    have hP : P.card ≤ d := Finset.card_image_le.trans (by simp)
    obtain ⟨S, hS, hs⟩ := hni P hP
    refine ⟨S, fun u => (hS u).trans_lt hd, ?_⟩
    exact hs.comp fun o (j : {j // j ≠ t}) => o ⟨G.out k j, Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)⟩
  have h := outputs_isUniform (c := fun x r => G.output x r k) hzero_mul hmul_zero hsurj hsum hsim 0
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact ⟨_, (Nat.mul_comm _ _).trans h |>.symm⟩

/-- The bound `d ≤ m` for a gadget with `m` random elements. -/
theorem le_randomness_of_isLooseNI [Nontrivial V] {m : ℕ}
    (G : Gadget (Fin 2) κ nI (d + 1) V (Fin m → V) W) (k : κ)
    (hd : d < nI) (hzero_mul : ∀ β, mul 0 β = 0) (hmul_zero : ∀ α, mul α 0 = 0)
    (hsurj : ∀ γ, ∃ α β, mul α β = γ)
    (hsum : ∀ x r, ∑ j, G.wire (G.out k j) x r = mul (∑ i, x 0 i) (∑ i, x 1 i))
    (hni : IsLooseNI G d) : d ≤ m := by
  have h := card_pow_dvd_card_of_isLooseNI G k hd hzero_mul hmul_zero hsurj hsum hni
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_dvd_pow_iff_le_right Fintype.one_lt_card).mp h

/-- Let `G` be a multiplication gadget over a finite commutative ring, for example a finite field,
with `d + 1` shares for each input and for the output. If `G` is `d`-non-interfering, then `G` uses
at least `d` random elements.

The theorem has no condition on the form of the output shares and no condition on the random
values. It gives more than Proposition 5.6 of Belaïd et al. (CRYPTO 2017). -/
theorem le_randomness_of_isNI {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {m : ℕ} {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (hni : IsNI G d) : d ≤ m :=
  le_randomness_of_isLooseNI G 0 (Nat.lt_succ_self d) zero_mul mul_zero
    (fun γ => ⟨γ, 1, mul_one γ⟩) (fun x r => hmul x r 0) hni.isLooseNI

end Bound

end MultRandomness

end Masking
