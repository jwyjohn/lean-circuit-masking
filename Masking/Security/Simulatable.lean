/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Gadget

/-!
# Perfect simulation

The security notions for masked gadgets use perfect simulation.
A simulator gets some input shares only. It must give the same distribution as the real
observation.

This file uses an equivalent definition without a simulator.
An observation is simulatable from the shares in `S` when its distribution is the same for each
two inputs that agree on `S`. The statement `simulatable_iff_exists_simulator` gives the
equivalence with the definition that has a simulator.

## Main definitions

* `Masking.AgreeOn S x x'`: the inputs `x` and `x'` have the same shares at the positions in `S`.
* `Masking.Simulatable obs S`: the distribution of `obs x` depends only on the shares in `S`.
-/

@[expose] public section

namespace Masking

variable {ι : Type*} {n : ℕ} {V R Ω Ω' : Type*}

/-- The inputs `x` and `x'` have the same shares at the positions in `S`. -/
def AgreeOn (S : ι → Finset (Fin n)) (x x' : ι → Fin n → V) : Prop :=
  ∀ i, ∀ j ∈ S i, x i j = x' i j

/-- The distribution of `obs x` (the randomness is uniform) depends only on the shares in `S`. -/
def Simulatable [Fintype R] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) : Prop :=
  ∀ x x', AgreeOn S x x' → SameDist (obs x) (obs x')

instance AgreeOn.decidable [Fintype ι] [DecidableEq V] (S : ι → Finset (Fin n))
    (x x' : ι → Fin n → V) : Decidable (AgreeOn S x x') := by
  unfold AgreeOn
  infer_instance

instance Simulatable.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype Ω] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) : Decidable (Simulatable obs S) := by
  unfold Simulatable
  infer_instance

/-! ### Agreement -/

theorem AgreeOn.refl (S : ι → Finset (Fin n)) (x : ι → Fin n → V) : AgreeOn S x x :=
  fun _ _ _ => rfl

theorem AgreeOn.symm {S : ι → Finset (Fin n)} {x x' : ι → Fin n → V} (h : AgreeOn S x x') :
    AgreeOn S x' x :=
  fun i j hj => (h i j hj).symm

theorem AgreeOn.trans {S : ι → Finset (Fin n)} {x x' x'' : ι → Fin n → V} (h : AgreeOn S x x')
    (h' : AgreeOn S x' x'') : AgreeOn S x x'' :=
  fun i j hj => (h i j hj).trans (h' i j hj)

/-- Agreement on a larger set gives agreement on a smaller set. -/
theorem AgreeOn.mono {S S' : ι → Finset (Fin n)} {x x' : ι → Fin n → V} (h : AgreeOn S' x x')
    (hS : ∀ i, S i ⊆ S' i) : AgreeOn S x x' :=
  fun i j hj => h i j (hS i hj)

theorem agreeOn_union [DecidableEq (Fin n)] (S S' : ι → Finset (Fin n)) (x x' : ι → Fin n → V) :
    AgreeOn (fun i => S i ∪ S' i) x x' ↔ AgreeOn S x x' ∧ AgreeOn S' x x' := by
  sorry

theorem agreeOn_univ (x x' : ι → Fin n → V) : AgreeOn (fun _ => Finset.univ) x x' ↔ x = x' := by
  sorry

/-! ### Simulation -/

section

variable [Fintype R] [DecidableEq Ω] [DecidableEq Ω']

/-- More shares make the simulation easier. -/
theorem Simulatable.mono {obs : (ι → Fin n → V) → R → Ω} {S S' : ι → Finset (Fin n)}
    (h : Simulatable obs S) (hS : ∀ i, S i ⊆ S' i) : Simulatable obs S' := by
  sorry

/-- A function of a simulatable observation is simulatable. -/
theorem Simulatable.comp {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : Simulatable obs S) (g : Ω → Ω') : Simulatable (fun x r => g (obs x r)) S := by
  sorry

/-- Each observation is simulatable from all shares. -/
theorem simulatable_univ (obs : (ι → Fin n → V) → R → Ω) :
    Simulatable obs (fun _ => Finset.univ) := by
  sorry

/-- An observation that is a function of the shares in `S` and of the randomness is simulatable
from `S`. -/
theorem simulatable_of_pointwise {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : ∀ x x', AgreeOn S x x' → ∀ r, obs x r = obs x' r) : Simulatable obs S := by
  sorry

/-- An observation that has a uniform distribution for each input is simulatable from no
shares. -/
theorem simulatable_empty_of_isUniform [Fintype Ω] {obs : (ι → Fin n → V) → R → Ω}
    (h : ∀ x, IsUniform (obs x)) : Simulatable obs (fun _ => ∅) := by
  sorry

/-- The equivalence with the definition that has a simulator.
The simulator gets the shares in `S` and its own randomness. -/
theorem simulatable_iff_exists_simulator [Inhabited V] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔
      ∃ sim : ((i : ι) → S i → V) → R → Ω,
        ∀ x, SameDist (obs x) (sim fun i j => x i j.1) := by
  sorry

/-- Simulation in two stages.
The first stage `obs₁` is simulatable from `S`. For each fixed value of the first stage, the
second stage `obs₂` has a distribution that depends only on the first stage.
Then the pair of the two stages is simulatable from `S`.

This is the common step of all composition proofs. -/
theorem Simulatable.bind {R' Ω'' : Type*} [Fintype R'] [DecidableEq Ω'']
    {obs₁ : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)} (h₁ : Simulatable obs₁ S)
    (obs₂ : Ω → R' → Ω'') :
    Simulatable (fun x (r : R × R') => (obs₁ x r.1, obs₂ (obs₁ x r.1) r.2)) S := by
  sorry

end

end Masking
