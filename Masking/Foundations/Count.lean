/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic

/-!
# Counting semantics for uniform randomness

On a nonempty finite space `R`, a uniform draw gives `f : R → Ω` the probability
`count f v / |R|` at `v`. A uniform draw from a product gives independent coordinates.
Functions of the same draw can be dependent.

The decision procedures for `SameDist` and `IsUniform` enumerate the sample spaces
and the result type. They require `Fintype` instances and decidable equality on results.

## Main definitions

* `Masking.count f v`: the number of sample points `r` with `f r = v`.
* `Masking.SameDist f g`: `f` and `g` have the same distribution. The sample spaces can be different.
* `Masking.IsUniform f`: `f` is uniform on its codomain.

## Implementation notes

`SameDist` compares the two counts after cross-multiplication with the sizes of the sample spaces.
If either space is empty, both products are zero for every value.
-/

@[expose] public section

namespace Masking

variable {R R' R'' S S' Ω Ω' : Type*}

/-- `count f v` is the number of sample points `r` such that `f r = v`. -/
def count [Fintype R] [DecidableEq Ω] (f : R → Ω) (v : Ω) : ℕ :=
  (Finset.univ.filter fun r => f r = v).card

/-- Compare counts by cross multiplication. For nonempty uniform sample spaces this
expresses equality of distributions. An empty space satisfies every such comparison. -/
def SameDist [Fintype R] [Fintype R'] [DecidableEq Ω] (f : R → Ω) (g : R' → Ω) : Prop :=
  ∀ v, count f v * Fintype.card R' = count g v * Fintype.card R

instance SameDist.decidable [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω]
    (f : R → Ω) (g : R' → Ω) : Decidable (SameDist f g) := by
  unfold SameDist
  infer_instance

/-- Each value has the same number of preimages. This gives a uniform probability law
when the sample space is nonempty. On an empty space all counts are zero. -/
def IsUniform [Fintype R] [Fintype Ω] [DecidableEq Ω] (f : R → Ω) : Prop :=
  ∀ v, count f v * Fintype.card Ω = Fintype.card R

instance IsUniform.decidable [Fintype R] [Fintype Ω] [DecidableEq Ω] (f : R → Ω) :
    Decidable (IsUniform f) := by
  unfold IsUniform
  infer_instance

/-! ### Basic facts about `count` -/

section Count

variable [Fintype R] [DecidableEq Ω]

/-- The counts of all values add up to the size of the sample space. -/
theorem sum_count [Fintype Ω] (f : R → Ω) : ∑ v, count f v = Fintype.card R := by
  simp [count, Finset.sum_card_fiberwise_eq_card_filter]

/-- A value that `f` does not reach has count zero. -/
theorem count_eq_zero_iff (f : R → Ω) (v : Ω) : count f v = 0 ↔ ∀ r, f r ≠ v := by
  simp [count, Finset.filter_eq_empty_iff]

/-- The count of a constant function. -/
theorem count_const (c v : Ω) :
    count (fun _ : R => c) v = if c = v then Fintype.card R else 0 := by
  by_cases h : c = v <;> simp [count, h]

/-- A change of the sample space by a bijection does not change the counts. -/
theorem count_comp_equiv [Fintype R'] (e : R ≃ R') (g : R' → Ω) (v : Ω) :
    count (g ∘ e) v = count g v := by
  exact Finset.card_equiv e (by simp)

/-- The count of `h ∘ f` is the sum of the counts of `f` on the fibre of `h`. -/
theorem count_comp [Fintype Ω] [DecidableEq Ω'] (f : R → Ω) (h : Ω → Ω') (w : Ω') :
    count (h ∘ f) w = ∑ v ∈ Finset.univ.filter (fun v => h v = w), count f v := by
  simp [count, Finset.sum_card_fiberwise_eq_card_filter]

private theorem count_eq_sum (f : R → Ω) (v : Ω) :
    count f v = ∑ r, if f r = v then 1 else 0 := by
  simp [count]

/-- Randomness that `f` does not use multiplies each count by the size of that randomness. -/
theorem count_fst [Fintype R'] (f : R → Ω) (v : Ω) :
    count (fun p : R × R' => f p.1) v = count f v * Fintype.card R' := by
  rw [count_eq_sum, Fintype.sum_prod_type, count_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : f r = v <;> simp [h]

/-- The count of a two-stage experiment: first `f`, then `g` with independent randomness. -/
theorem count_bind [Fintype S] [Fintype Ω] [DecidableEq Ω'] (f : R → Ω) (g : Ω → S → Ω') (w : Ω') :
    count (fun p : R × S => g (f p.1) p.2) w = ∑ v, count f v * count (g v) w := by
  rw [count_eq_sum, Fintype.sum_prod_type]
  change ∑ r, (∑ s, if g (f r) s = w then 1 else 0) = _
  simp_rw [← count_eq_sum]
  simpa [count] using (Finset.sum_fiberwise' Finset.univ f (fun v => count (g v) w)).symm

end Count

/-! ### Basic facts about `SameDist` -/

section SameDist

variable [Fintype R] [Fintype R'] [Fintype R''] [DecidableEq Ω]

@[refl]
theorem SameDist.refl (f : R → Ω) : SameDist f f := by
  exact fun _ => rfl

theorem SameDist.symm {f : R → Ω} {g : R' → Ω} (h : SameDist f g) : SameDist g f := by
  exact fun v => (h v).symm

/-- `SameDist` is transitive. The middle sample space must not be empty. -/
theorem SameDist.trans [Nonempty R'] {f : R → Ω} {g : R' → Ω} {h : R'' → Ω}
    (hfg : SameDist f g) (hgh : SameDist g h) : SameDist f h := by
  intro v
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := R'))
  rw [Nat.mul_right_comm, hfg, Nat.mul_right_comm, hgh, Nat.mul_right_comm]

/-- On one non-empty sample space, `SameDist` means that all counts are equal. -/
theorem sameDist_iff_count_eq [Nonempty R] (f g : R → Ω) :
    SameDist f g ↔ ∀ v, count f v = count g v := by
  exact ⟨fun h v => Nat.eq_of_mul_eq_mul_right Fintype.card_pos (h v),
    fun h v => by rw [h v]⟩

/-- Post-processing keeps `SameDist`. -/
theorem SameDist.comp [Fintype Ω] [DecidableEq Ω'] {f : R → Ω} {g : R' → Ω}
    (h : SameDist f g) (φ : Ω → Ω') : SameDist (φ ∘ f) (φ ∘ g) := by
  intro v
  simp only [count_comp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i

/-- A bijection between the sample spaces keeps the distribution. -/
theorem sameDist_comp_equiv (e : R ≃ R') (g : R' → Ω) : SameDist (g ∘ e) g := by
  intro v
  rw [count_comp_equiv, Fintype.card_congr e]

/-- Randomness that `f` does not use does not change the distribution. -/
theorem sameDist_fst (f : R → Ω) : SameDist (fun p : R × R' => f p.1) f := by
  intro v
  rw [count_fst, Fintype.card_prod, Nat.mul_right_comm, Nat.mul_assoc]

/-- Randomness that `f` does not use does not change the distribution. -/
theorem sameDist_snd (f : R' → Ω) : SameDist (fun p : R × R' => f p.2) f := by
  intro v
  change count ((fun p : R' × R => f p.1) ∘ Equiv.prodComm R R') v * _ = _
  rw [count_comp_equiv, count_fst, Fintype.card_prod, Nat.mul_assoc]

/-- Two-stage experiments: equal first stages give equal results. -/
theorem SameDist.bind [Fintype S] [Fintype Ω] [DecidableEq Ω'] {f : R → Ω} {f' : R' → Ω}
    (h : SameDist f f') (g : Ω → S → Ω') :
    SameDist (fun p : R × S => g (f p.1) p.2) (fun p : R' × S => g (f' p.1) p.2) := by
  intro w
  simp only [count_bind, Fintype.card_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.mul_mul_mul_comm, h v, Nat.mul_mul_mul_comm]

/-- Two-stage experiments: equal second stages (for each first value) give equal results. -/
theorem sameDist_bind_congr [Fintype S] [Fintype S'] [Fintype Ω] [DecidableEq Ω']
    (f : R → Ω) {g : Ω → S → Ω'} {g' : Ω → S' → Ω'} (h : ∀ v, SameDist (g v) (g' v)) :
    SameDist (fun p : R × S => g (f p.1) p.2) (fun p : R × S' => g' (f p.1) p.2) := by
  intro w
  simp only [count_bind, Fintype.card_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.mul_mul_mul_comm, h v w, Nat.mul_mul_mul_comm]

end SameDist

/-! ### Uniform random variables -/

section Uniform

variable [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω]

/-- Two uniform random variables on the same codomain have the same distribution. -/
theorem IsUniform.sameDist {f : R → Ω} {g : R' → Ω} (hf : IsUniform f) (hg : IsUniform g) :
    SameDist f g := by
  intro v
  rw [← hf v, ← hg v, Nat.mul_left_comm]

/-- A bijection from the sample space to the codomain is uniform. -/
theorem isUniform_of_bijective {f : R → Ω} (hf : Function.Bijective f) : IsUniform f := by
  intro v
  let e := Equiv.ofBijective f hf
  change count (id ∘ e) v * _ = _
  rw [count_comp_equiv, Fintype.card_congr e]
  rw [count_eq_sum]
  simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]

/-- A bijection after a uniform random variable is uniform. -/
theorem IsUniform.comp_bijective {f : R → Ω} (hf : IsUniform f) {φ : Ω → Ω}
    (hφ : Function.Bijective φ) : IsUniform (φ ∘ f) := by
  intro v
  obtain ⟨u, rfl⟩ := hφ.surjective v
  simpa [count, hφ.injective.eq_iff] using hf u

/-- Randomness that `f` does not use keeps `f` uniform. -/
theorem IsUniform.fst {f : R → Ω} (hf : IsUniform f) :
    IsUniform (fun p : R × R' => f p.1) := by
  intro v
  rw [count_fst, Fintype.card_prod, Nat.mul_right_comm, hf]

/-- One-time pad in a finite group: `x + r` is uniform when `r` is uniform. -/
theorem isUniform_add_left {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (x : G) :
    IsUniform (fun r : G => x + r) := by
  apply isUniform_of_bijective
  exact ⟨fun _ _ h => add_left_cancel h, fun y => ⟨-x + y, add_neg_cancel_left x y⟩⟩

/-- One-time pad with XOR on bit vectors: `x ⊕ r` is uniform when `r` is uniform. -/
theorem isUniform_xor_left {k : ℕ} (x : BitVec k) : IsUniform (fun r : BitVec k => x ^^^ r) := by
  apply isUniform_of_bijective
  exact ⟨fun _ _ h => (BitVec.xor_right_inj x).mp h,
    fun y => ⟨x ^^^ y, by simp [← BitVec.xor_assoc]⟩⟩

/-- One-time pad that hides a function of independent randomness.
`f p.1 + p.2` is uniform, and it is independent of `p.1`. -/
theorem sameDist_add_mask {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [DecidableEq R]
    (f : R → G) :
    SameDist (fun p : R × G => (p.1, f p.1 + p.2)) (fun p : R × G => (p.1, p.2)) := by
  let e : R × G ≃ R × G :=
    { toFun := fun p => (p.1, f p.1 + p.2)
      invFun := fun p => (p.1, -f p.1 + p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact sameDist_comp_equiv e id

end Uniform

end Masking
