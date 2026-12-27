/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition

/-!
# Simulation from the decoded secrets

Lemma 7 of Bettale, Coron, Zeitoun (TCHES 2018) has a case that is not a standard clause:
the observations are simulatable from the XOR of all input shares.
This file gives the general notion. The simulator gets the shares in `S` and also the decoded
secret of each input. The case of Lemma 7 is the notion for `S = ∅`.

## Main definitions

* `Masking.SimulatableDec obs enc S`: the distribution of `obs x` depends only on the shares in
  `S` and on the decoded secrets.

## Main statements

* `Masking.Simulatable.simulatableDec`: the usual notion gives this notion.
* `Masking.simulatableDec_iff_exists_simulator`: the equivalence with a definition that has a
  simulator.
* `Masking.Simulatable.inter_dec`: let the value type be finite, let the encoding be surjective and
  private for `m` shares, and let `S i ∪ T i` have at most `m` shares for each input `i`. If an
  observation is simulatable from `S`, and also from `T` and the secrets, then it is simulatable from
  `S ∩ T`. It is not sufficient that the shares in `S ∪ T` do not fix the secret: they must have no
  information on it. The hypothesis on the privacy says this.
* `Masking.Simulatable.empty_of_dec`: the case `T i = ∅`. Then the observation is simulatable from no
  input. The Boolean encoding with `n + 1` shares has the hypotheses for `m = n`. Thus an observation of
  the gadget `C n` that is in the two cases of Lemma 7 at the same time is independent of the input.
* `Masking.SimulatableDec.comp_obs`: composition. The secret of the middle sharing is a function
  of the input secrets, because the first gadget is correct. Thus the request for a middle secret
  needs no probe on the middle shares.
* `Masking.decode_eq_of_simulatable_outputs`: if all output shares of a correct gadget are simulatable
  from `S`, then two inputs that agree on `S` have the same decoded result.

## References

* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to Arithmetic
  Masking*, TCHES 2018, Lemma 7.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {n nI nM nO : ℕ} {V R R₁ R₂ W W₁ W₂ Ω Ω' : Type*}

/-- The distribution of `obs x` depends only on the shares in `S` and on the decoded secrets. -/
def SimulatableDec [Fintype R] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (enc : Encoding n V) (S : ι → Finset (Fin n)) : Prop :=
  ∀ x x', AgreeOn S x x' → (∀ i, enc.decode (x i) = enc.decode (x' i)) →
    SameDist (obs x) (obs x')

/-- The notion is decidable for finite types. The procedure is exhaustive. -/
instance SimulatableDec.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype Ω] [DecidableEq Ω] (obs : (ι → Fin n → V) → R → Ω)
    (enc : Encoding n V) (S : ι → Finset (Fin n)) : Decidable (SimulatableDec obs enc S) := by
  unfold SimulatableDec
  infer_instance

section

variable [Fintype R] [DecidableEq Ω] [DecidableEq Ω']
variable {obs : (ι → Fin n → V) → R → Ω} {enc : Encoding n V} {S T : ι → Finset (Fin n)}

/-- A simulator can ignore the decoded secrets. -/
theorem Simulatable.simulatableDec (h : Simulatable obs S) (enc : Encoding n V) :
    SimulatableDec obs enc S :=
  fun x x' hx _ => h x x' hx

/-- More shares make the simulation easier. -/
theorem SimulatableDec.mono (h : SimulatableDec obs enc S) (hS : ∀ i, S i ⊆ T i) :
    SimulatableDec obs enc T :=
  fun x x' hx => h x x' (hx.mono hS)

/-- A function of the observation is simulatable from the same data. -/
theorem SimulatableDec.comp (h : SimulatableDec obs enc S) (g : Ω → Ω') :
    SimulatableDec (fun x r => g (obs x r)) enc S := by
  intro x x' hx hd
  obtain ⟨e, he⟩ := (h x x' hx hd).exists_equiv
  exact sameDist_of_equiv e fun r => congrArg g (he r)

/-- The equivalence with the definition that has a simulator. The simulator gets the shares in
`S`, the decoded secrets, and its own randomness. -/
theorem simulatableDec_iff_exists_simulator [Inhabited V] (obs : (ι → Fin n → V) → R → Ω)
    (enc : Encoding n V) (S : ι → Finset (Fin n)) :
    SimulatableDec obs enc S ↔
      ∃ sim : ((i : ι) → S i → V) → (ι → V) → R → Ω,
        ∀ x, SameDist (obs x) (sim (fun i j => x i j.1) fun i => enc.decode (x i)) := by
  classical
  constructor
  · intro h
    let P (y : (i : ι) → S i → V) (s : ι → V) (x : ι → Fin n → V) :=
      (∀ i (j : S i), x i j.1 = y i j) ∧ ∀ i, enc.decode (x i) = s i
    refine ⟨fun y s => if hx : ∃ x, P y s x then obs hx.choose else obs fun _ _ => default, ?_⟩
    intro x
    have hx : ∃ x', P (fun i j => x i j.1) (fun i => enc.decode (x i)) x' :=
      ⟨x, fun _ _ => rfl, fun _ => rfl⟩
    simp only [hx, ↓reduceDIte]
    exact h _ _ (fun i j hj => (hx.choose_spec.1 i ⟨j, hj⟩).symm)
      fun i => (hx.choose_spec.2 i).symm
  · rintro ⟨sim, h⟩ x x' hx hd
    have he : (fun i (j : S i) => x i j.1) = fun i (j : S i) => x' i j.1 :=
      funext fun i => funext fun j => hx i j.1 j.2
    have hd : (fun i => enc.decode (x i)) = fun i => enc.decode (x' i) := funext hd
    intro v
    exact ((h x v).trans (by rw [he, hd])).trans (h x' v).symm

/-- Let the encoding be surjective and private for `m` shares. Then for each set `U` of at most `m`
shares, each choice of the values in `U`, and each secret, there is a sharing of this secret with these
values. -/
theorem Encoding.IsPrivate.exists_completion [Fintype V] [DecidableEq V] {m : ℕ}
    (hp : enc.IsPrivate m) (hs : enc.IsSurjective) (U : Finset (Fin n)) (hU : U.card ≤ m)
    (z : Fin n → V) (s : V) : ∃ y, (∀ j ∈ U, y j = z j) ∧ enc.decode y = s := by
  let v := U.restrict (π := fun _ => V) z
  obtain ⟨y₀, hy₀⟩ := hs s
  have h := hp U hU (enc.decode z) s v
  have hpos : 0 < count (fun x : enc.Sharing (enc.decode z) => U.restrict x.1) v :=
    Finset.card_pos.mpr ⟨⟨z, rfl⟩, by simp [v]⟩
  have hcard : 0 < Fintype.card (enc.Sharing s) := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
  have hne : count (fun x : enc.Sharing s => U.restrict x.1) v ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at h
    exact (Nat.mul_pos hpos hcard).ne' h
  rw [Ne, count_eq_zero_iff] at hne
  push Not at hne
  obtain ⟨y, hy⟩ := hne
  exact ⟨y.1, fun j hj => congrFun hy ⟨j, hj⟩, y.2⟩

/-- Two simulations give a simulation from the intersection. The first simulation uses the shares
in `S`. The second simulation uses the shares in `T` and the secrets. The encoding must be surjective
and private for `m` shares, and `S i ∪ T i` must have at most `m` shares for each input `i`. -/
theorem Simulatable.inter_dec [Fintype V] [DecidableEq V] (h : Simulatable obs S)
    (h' : SimulatableDec obs enc T) {m : ℕ} (hp : enc.IsPrivate m) (hs : enc.IsSurjective)
    (hm : ∀ i, (S i ∪ T i).card ≤ m) : Simulatable obs (fun i => S i ∩ T i) := by
  intro x x' hx
  have hy (i : ι) := hp.exists_completion hs (S i ∪ T i) (hm i)
    (fun j => if j ∈ S i then x i j else x' i j) (enc.decode (x' i))
  choose y hy hd using hy
  have h₁ : AgreeOn S x y := fun i j hj => by
    rw [hy i j (Finset.mem_union_left _ hj), ite_eq_left hj]
  have h₂ : AgreeOn T y x' := fun i j hj => by
    rw [hy i j (Finset.mem_union_right _ hj)]
    split
    · rename_i hj'
      exact hx i j (Finset.mem_inter.mpr ⟨hj', hj⟩)
    · rfl
  intro v
  rw [(h x y h₁).count_eq v, (h' y x' h₂ hd).count_eq v]

/-- Let the encoding be surjective and private for `m` shares. An observation that is simulatable from
at most `m` shares of each input, and also from the secrets, is simulatable from no input. -/
theorem Simulatable.empty_of_dec [Fintype V] [DecidableEq V] (h : Simulatable obs S)
    (h' : SimulatableDec obs enc fun _ => ∅) {m : ℕ} (hp : enc.IsPrivate m)
    (hs : enc.IsSurjective) (hm : ∀ i, (S i).card ≤ m) : Simulatable obs fun _ => ∅ := by
  simpa using h.inter_dec h' hp hs (by simpa using hm)

end

section

variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]

/-- Restrict the simulated observations to a subset of the probed wires. -/
theorem SimulatableDec.restrict_obs [Fintype R] {G : Gadget ι κ nI nO V R W}
    {P Q : Finset W} {enc : Encoding nI V} {S : ι → Finset (Fin nI)}
    (hs : SimulatableDec (G.obs Q) enc S) (h : P ⊆ Q) : SimulatableDec (G.obs P) enc S :=
  hs.comp (Finset.restrict₂ (π := fun _ => V) h)

omit [DecidableEq W₁] [DecidableEq W₂] in
/-- Composition of simulations that use decoded secrets. The simulation of the second gadget uses
the middle shares in `T` and the middle secrets. The probes `Q₁` on the first gadget must contain the
output wires for the middle shares in `T`, and they can contain other wires. The middle secrets are
functions of the input secrets. Thus a request for only the middle secrets (`T = ∅`) adds no wire to
`Q₁`. -/
theorem SimulatableDec.comp_obs {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {encI : Encoding nI V} {encM : Encoding nM V} {f : (ι → V) → κ → V}
    (hG : Implements G₁ encI encM f) {Q₁ : Finset W₁} {Q₂ : Finset W₂}
    {S : ι → Finset (Fin nI)} {T : κ → Finset (Fin nM)}
    (h₁ : SimulatableDec (G₁.obs Q₁) encI S) (h₂ : SimulatableDec (G₂.obs Q₂) encM T)
    (hm : ∀ k j, j ∈ T k → G₁.out k j ∈ Q₁) :
    SimulatableDec ((G₂.comp G₁).obs (Q₁.disjSum Q₂)) encI S := by
  intro x x' hx hd
  obtain ⟨e, he⟩ := (h₁ x x' hx hd).exists_equiv
  have hmid (r : R₁) : AgreeOn T (G₁.output x r) (G₁.output x' (e r)) :=
    fun k j hj => (congrFun (he r) ⟨_, hm k j hj⟩).symm
  have hsec (r : R₁) (k : κ) :
      encM.decode (G₁.output x r k) = encM.decode (G₁.output x' (e r) k) := by
    rw [hG x r k, hG x' (e r) k, funext hd]
  have hnext (r : R₁) := (h₂ _ _ (hmid r) (hsec r)).exists_equiv
  apply sameDist_of_equiv (e.prodShear fun r => (hnext r).choose)
  intro r
  funext w
  rcases w with ⟨w | w, hw⟩
  · exact congrFun (he r.1) ⟨w, Finset.inl_mem_disjSum.mp hw⟩
  · exact congrFun ((hnext r.1).choose_spec r.2) ⟨w, Finset.inr_mem_disjSum.mp hw⟩

/-- Let the random space be not empty, and let all output shares of a correct gadget be simulatable from
the shares in `S`. Then two inputs that agree on `S` have the same decoded result. To show that a set
`S` is not sufficient, find two inputs that agree on `S` and have different results. For a constant
function `f` the conclusion is always true. The application to Lemma 7 is
`Masking.bczCore_outputs_not_simulatable`. -/
theorem decode_eq_of_simulatable_outputs [Nonempty R₁] [Fintype κ] {G : Gadget ι κ nI nO V R₁ W₁}
    {encI : Encoding nI V} {encO : Encoding nO V} {f : (ι → V) → κ → V}
    (hG : Implements G encI encO f) {S : ι → Finset (Fin nI)}
    (h : Simulatable (G.obs (G.outWires Finset.univ)) S) {x x' : ι → Fin nI → V}
    (hx : AgreeOn S x x') :
    f (fun i => encI.decode (x i)) = f (fun i => encI.decode (x' i)) := by
  obtain ⟨e, he⟩ := (h x x' hx).exists_equiv
  obtain ⟨r⟩ := ‹Nonempty R₁›
  funext k
  rw [← hG x r k, ← hG x' (e r) k]
  congr 1
  funext j
  exact (congrFun (he r) ⟨G.out k j,
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩⟩).symm

end

end Masking
