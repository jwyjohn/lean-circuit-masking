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

/-!
# Counting semantics for uniform randomness

A masked circuit uses random values from a finite sample space `R`.
All random values are uniform and independent.
Thus the distribution of a random variable `f : R → Ω` is given by the numbers
`count f v = #{r | f r = v}`.

This file uses these numbers as the primary definition of "distribution".
The definitions are decidable, and they do not use real numbers or measure theory.

## Main definitions

* `Masking.count f v`: the number of sample points `r` with `f r = v`.
* `Masking.SameDist f g`: `f` and `g` have the same distribution. The sample spaces can be different.
* `Masking.IsUniform f`: `f` is uniform on its codomain.

## Implementation notes

`SameDist` compares the two counts after cross-multiplication with the sizes of the sample spaces.
Thus the definition has no division.
-/

@[expose] public section

namespace Masking

variable {R R' R'' S S' Ω Ω' : Type*}

/-- `count f v` is the number of sample points `r` such that `f r = v`. -/
def count [Fintype R] [DecidableEq Ω] (f : R → Ω) (v : Ω) : ℕ :=
  (Finset.univ.filter fun r => f r = v).card

/-- `SameDist f g`: the random variables `f` and `g` have the same distribution.
The sample spaces `R` and `R'` are uniform. They can be different. -/
def SameDist [Fintype R] [Fintype R'] [DecidableEq Ω] (f : R → Ω) (g : R' → Ω) : Prop :=
  ∀ v, count f v * Fintype.card R' = count g v * Fintype.card R

instance SameDist.decidable [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω]
    (f : R → Ω) (g : R' → Ω) : Decidable (SameDist f g) := by
  unfold SameDist
  infer_instance

/-- `IsUniform f`: each value of the finite codomain has the same probability. -/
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
  sorry

/-- A value that `f` does not reach has count zero. -/
theorem count_eq_zero_iff (f : R → Ω) (v : Ω) : count f v = 0 ↔ ∀ r, f r ≠ v := by
  sorry

/-- The count of a constant function. -/
theorem count_const (c v : Ω) :
    count (fun _ : R => c) v = if c = v then Fintype.card R else 0 := by
  sorry

/-- A change of the sample space by a bijection does not change the counts. -/
theorem count_comp_equiv [Fintype R'] (e : R ≃ R') (g : R' → Ω) (v : Ω) :
    count (g ∘ e) v = count g v := by
  sorry

/-- The count of `h ∘ f` is the sum of the counts of `f` on the fibre of `h`. -/
theorem count_comp [Fintype Ω] [DecidableEq Ω'] (f : R → Ω) (h : Ω → Ω') (w : Ω') :
    count (h ∘ f) w = ∑ v ∈ Finset.univ.filter (fun v => h v = w), count f v := by
  sorry

/-- Randomness that `f` does not use multiplies each count by the size of that randomness. -/
theorem count_fst [Fintype R'] (f : R → Ω) (v : Ω) :
    count (fun p : R × R' => f p.1) v = count f v * Fintype.card R' := by
  sorry

/-- The count of a two-stage experiment: first `f`, then `g` with independent randomness. -/
theorem count_bind [Fintype S] [Fintype Ω] [DecidableEq Ω'] (f : R → Ω) (g : Ω → S → Ω') (w : Ω') :
    count (fun p : R × S => g (f p.1) p.2) w = ∑ v, count f v * count (g v) w := by
  sorry

end Count

/-! ### Basic facts about `SameDist` -/

section SameDist

variable [Fintype R] [Fintype R'] [Fintype R''] [DecidableEq Ω]

@[refl]
theorem SameDist.refl (f : R → Ω) : SameDist f f := by
  sorry

theorem SameDist.symm {f : R → Ω} {g : R' → Ω} (h : SameDist f g) : SameDist g f := by
  sorry

/-- `SameDist` is transitive. The middle sample space must not be empty. -/
theorem SameDist.trans [Nonempty R'] {f : R → Ω} {g : R' → Ω} {h : R'' → Ω}
    (hfg : SameDist f g) (hgh : SameDist g h) : SameDist f h := by
  sorry

/-- On one non-empty sample space, `SameDist` means that all counts are equal. -/
theorem sameDist_iff_count_eq [Nonempty R] (f g : R → Ω) :
    SameDist f g ↔ ∀ v, count f v = count g v := by
  sorry

/-- Post-processing keeps `SameDist`. -/
theorem SameDist.comp [Fintype Ω] [DecidableEq Ω'] {f : R → Ω} {g : R' → Ω}
    (h : SameDist f g) (φ : Ω → Ω') : SameDist (φ ∘ f) (φ ∘ g) := by
  sorry

/-- A bijection between the sample spaces keeps the distribution. -/
theorem sameDist_comp_equiv (e : R ≃ R') (g : R' → Ω) : SameDist (g ∘ e) g := by
  sorry

/-- Randomness that `f` does not use does not change the distribution. -/
theorem sameDist_fst (f : R → Ω) : SameDist (fun p : R × R' => f p.1) f := by
  sorry

/-- Randomness that `f` does not use does not change the distribution. -/
theorem sameDist_snd (f : R' → Ω) : SameDist (fun p : R × R' => f p.2) f := by
  sorry

/-- Two-stage experiments: equal first stages give equal results. -/
theorem SameDist.bind [Fintype S] [Fintype Ω] [DecidableEq Ω'] {f : R → Ω} {f' : R' → Ω}
    (h : SameDist f f') (g : Ω → S → Ω') :
    SameDist (fun p : R × S => g (f p.1) p.2) (fun p : R' × S => g (f' p.1) p.2) := by
  sorry

/-- Two-stage experiments: equal second stages (for each first value) give equal results. -/
theorem sameDist_bind_congr [Fintype S] [Fintype S'] [Fintype Ω] [DecidableEq Ω']
    (f : R → Ω) {g : Ω → S → Ω'} {g' : Ω → S' → Ω'} (h : ∀ v, SameDist (g v) (g' v)) :
    SameDist (fun p : R × S => g (f p.1) p.2) (fun p : R × S' => g' (f p.1) p.2) := by
  sorry

end SameDist

/-! ### Uniform random variables -/

section Uniform

variable [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω]

/-- Two uniform random variables on the same codomain have the same distribution. -/
theorem IsUniform.sameDist {f : R → Ω} {g : R' → Ω} (hf : IsUniform f) (hg : IsUniform g) :
    SameDist f g := by
  sorry

/-- A bijection from the sample space to the codomain is uniform. -/
theorem isUniform_of_bijective {f : R → Ω} (hf : Function.Bijective f) : IsUniform f := by
  sorry

/-- A bijection after a uniform random variable is uniform. -/
theorem IsUniform.comp_bijective {f : R → Ω} (hf : IsUniform f) {φ : Ω → Ω}
    (hφ : Function.Bijective φ) : IsUniform (φ ∘ f) := by
  sorry

/-- Randomness that `f` does not use keeps `f` uniform. -/
theorem IsUniform.fst {f : R → Ω} (hf : IsUniform f) :
    IsUniform (fun p : R × R' => f p.1) := by
  sorry

/-- One-time pad in a finite group: `x + r` is uniform when `r` is uniform. -/
theorem isUniform_add_left {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (x : G) :
    IsUniform (fun r : G => x + r) := by
  sorry

/-- One-time pad with XOR on bit vectors: `x ⊕ r` is uniform when `r` is uniform. -/
theorem isUniform_xor_left {k : ℕ} (x : BitVec k) : IsUniform (fun r : BitVec k => x ^^^ r) := by
  sorry

/-- One-time pad that hides a function of independent randomness.
`f p.1 + p.2` is uniform, and it is independent of `p.1`. -/
theorem sameDist_add_mask {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [DecidableEq R]
    (f : R → G) :
    SameDist (fun p : R × G => (p.1, f p.1 + p.2)) (fun p : R × G => (p.1, p.2)) := by
  sorry

end Uniform

end Masking
