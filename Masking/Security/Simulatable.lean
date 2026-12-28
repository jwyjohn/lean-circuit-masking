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

An observation is simulatable from `S` when its distribution agrees on any two full
input tuples that agree on `S`. For inhabited share values,
`simulatable_iff_exists_simulator` gives an equivalent definition with a simulator.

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

/-- Compare observation counts on the full product of input shares. For a nonempty
uniform tape, the observation law depends only on the shares in `S`. -/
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
  constructor
  · exact fun h => ⟨h.mono (fun _ => Finset.subset_union_left),
      h.mono (fun _ => Finset.subset_union_right)⟩
  · rintro ⟨h, h'⟩ i j hj
    exact (Finset.mem_union.mp hj).elim (h i j) (h' i j)

theorem agreeOn_univ (x x' : ι → Fin n → V) : AgreeOn (fun _ => Finset.univ) x x' ↔ x = x' := by
  constructor
  · exact fun h => funext fun i => funext fun j => h i j (Finset.mem_univ j)
  · rintro rfl
    exact AgreeOn.refl _ _

/-! ### Simulation -/

section

variable [Fintype R] [DecidableEq Ω] [DecidableEq Ω']

/-- Pair sample points that give the same observed value. -/
theorem SameDist.exists_equiv {f g : R → Ω} (h : SameDist f g) :
    ∃ e : R ≃ R, ∀ r, g (e r) = f r := by
  cases isEmpty_or_nonempty R with
  | inl hR => exact ⟨Equiv.refl R, fun r => isEmptyElim r⟩
  | inr hR =>
    let e (v : Ω) : {r // f r = v} ≃ {r // g r = v} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact (sameDist_iff_count_eq f g).mp h v)
    refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
    exact fun r => (e (f r) ⟨r, rfl⟩).property

/-- A bijection matching each observation proves equality of distributions. -/
theorem sameDist_of_equiv {R' : Type*} [Fintype R'] {f : R → Ω} {g : R' → Ω}
    (e : R ≃ R') (h : ∀ r, g (e r) = f r) : SameDist f g := by
  rw [show f = g ∘ e from (funext h).symm]
  exact sameDist_comp_equiv _ _

/-- More shares make the simulation easier. -/
theorem Simulatable.mono {obs : (ι → Fin n → V) → R → Ω} {S S' : ι → Finset (Fin n)}
    (h : Simulatable obs S) (hS : ∀ i, S i ⊆ S' i) : Simulatable obs S' := by
  exact fun x x' hx => h x x' (hx.mono hS)

/-- A function of a simulatable observation is simulatable. -/
theorem Simulatable.comp {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : Simulatable obs S) (g : Ω → Ω') : Simulatable (fun x r => g (obs x r)) S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (h x x' hx).exists_equiv
  exact sameDist_of_equiv e (fun r => congrArg g (he r))

/-- Each observation is simulatable from all shares. -/
theorem simulatable_univ (obs : (ι → Fin n → V) → R → Ω) :
    Simulatable obs (fun _ => Finset.univ) := by
  intro x x' hx
  rw [(agreeOn_univ x x').mp hx]

/-- An observation that is a function of the shares in `S` and of the randomness is simulatable
from `S`. -/
theorem simulatable_of_pointwise {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : ∀ x x', AgreeOn S x x' → ∀ r, obs x r = obs x' r) : Simulatable obs S := by
  intro x x' hx
  rw [funext (h x x' hx)]

/-- An observation that has a uniform distribution for each input is simulatable from no
shares. -/
theorem simulatable_empty_of_isUniform [Fintype Ω] {obs : (ι → Fin n → V) → R → Ω}
    (h : ∀ x, IsUniform (obs x)) : Simulatable obs (fun _ => ∅) := by
  exact fun x x' _ => (h x).sameDist (h x')

/-- For inhabited share values, agreement is equivalent to simulation from the shares
in `S` and fresh randomness of type `R`. Filling the missing shares with `default`
gives a total function. The theorem places no resource bound on this function. -/
theorem simulatable_iff_exists_simulator [Inhabited V] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔
      ∃ sim : ((i : ι) → S i → V) → R → Ω,
        ∀ x, SameDist (obs x) (sim fun i j => x i j.1) := by
  constructor
  · intro h
    refine ⟨fun y => obs (fun i j => if hj : j ∈ S i then y i ⟨j, hj⟩ else default), ?_⟩
    intro x
    apply h
    intro i j hj
    simp [hj]
  · rintro ⟨sim, h⟩ x x' hx
    have he : (fun i (j : S i) => x i j.1) = (fun i (j : S i) => x' i j.1) :=
      funext fun i => funext fun j => hx i j.1 j.2
    intro v
    exact ((h x v).trans (by rw [he])).trans (h x' v).symm

/-- Simulation in two stages.
The first stage `obs₁` is simulatable from `S`. For each fixed value of the first stage, the
second stage `obs₂` has a distribution that depends only on the first stage.
Then the pair of the two stages is simulatable from `S` with a product tape. -/
theorem Simulatable.bind {R' Ω'' : Type*} [Fintype R'] [DecidableEq Ω'']
    {obs₁ : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)} (h₁ : Simulatable obs₁ S)
    (obs₂ : Ω → R' → Ω'') :
    Simulatable (fun x (r : R × R') => (obs₁ x r.1, obs₂ (obs₁ x r.1) r.2)) S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (h₁ x x' hx).exists_equiv
  apply sameDist_of_equiv (e.prodCongr (Equiv.refl R'))
  intro r
  exact congrArg (fun v => (v, obs₂ v r.2)) (he r.1)

end

end Masking
