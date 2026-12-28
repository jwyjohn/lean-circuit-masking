/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Masking.Security.Folklore.XorSum
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# The intersection lemma and the least simulation set

An observation that is simulatable from two sets of input shares is simulatable from their
intersection. This holds for each index type of the inputs. The number of shares of each input and
the randomness are finite, as in each gadget of the library.

If the number of inputs is finite, each observation has a least simulation set. It is the set of the
shares on which the observation depends. If the number of inputs is infinite, an observation can
have no least simulation set.

The lemma needs a condition on the domain of the inputs. The domain of `Masking.Simulatable` is
the set of all tuples of shares. The lemma can be false when the domain is the set of the sharings
of one fixed secret. This file gives a counterexample for Boolean masking. It also gives a
condition that is sufficient for each solvable encoding, and the exact condition for one input with
Boolean masking.

## Main definitions

* `Masking.SimulatableOn D obs S`: simulation for the inputs in the domain `D` only.
* `Masking.secretDomain enc s`: the inputs that are sharings of the fixed secrets `s`.
* `Masking.DependsOnShare obs i j`: a change of share `j` of input `i` alone can change the
  distribution of the observation.
* `Masking.simSupport obs`: the shares on which the observation depends.

## Main statements

* `Masking.Simulatable.inter`: the intersection lemma.
* `Masking.simulatable_iff_simSupport_subset`: for a finite number of inputs, `simSupport obs` is
  the least simulation set.
* `Masking.eq_simSupport_of_isLeast`: for each index type of the inputs, a least simulation set is
  equal to `simSupport obs`, if it exists.
* `Masking.exists_not_exists_isLeast_simulatable`: for an infinite number of inputs, an observation
  exists that has no least simulation set.
* `Masking.isNI_iff_card_simSupport`, `Masking.isSNI_iff_card_simSupport`,
  `Masking.isPINI_iff_card_simSupport`: for a finite number of inputs, each notion is a bound on
  `simSupport`. For NI and SNI, the bound is for each input. For PINI, the bound is for the union of
  the supports of all inputs, without the output indices `A`.
* `Masking.not_simulatableOn_inter`: the intersection lemma is false for the Boolean sharings of one
  fixed secret, for each number of shares that is at least two and each word size that is at least
  one.
* `Masking.SimulatableOn.inter_of_free`: for a solvable encoding and one fixed secret, the lemma is
  true when each input has a share that is in neither of the two sets.
* `Masking.forall_simulatableOn_inter_iff`: for one input with Boolean masking and one fixed secret,
  the lemma holds for each observation if and only if a share is in neither set, or one set contains
  the other.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {n nI nO : ℕ} {V R W Ω : Type*}

/-! ### Mixed inputs -/

/-- The input that has the shares of `x` at the positions in `S` and the shares of `x'` at all
other positions. -/
def mix (S : ι → Finset (Fin n)) (x x' : ι → Fin n → V) : ι → Fin n → V :=
  fun i j => if j ∈ S i then x i j else x' i j

theorem agreeOn_mix_left (S : ι → Finset (Fin n)) (x x' : ι → Fin n → V) :
    AgreeOn S x (mix S x x') :=
  fun _ _ hj => (ite_eq_left hj).symm

theorem agreeOn_mix_right {S₁ S₂ : ι → Finset (Fin n)} {x x' : ι → Fin n → V}
    (h : AgreeOn (fun i => S₁ i ∩ S₂ i) x x') : AgreeOn S₂ (mix S₁ x x') x' := by
  intro i j hj
  by_cases h₁ : j ∈ S₁ i
  · exact (ite_eq_left h₁).trans (h i j (Finset.mem_inter.mpr ⟨h₁, hj⟩))
  · exact ite_eq_right h₁

section

variable [Fintype R] [DecidableEq Ω]

/-- On one sample space, `SameDist` is transitive without a condition. -/
theorem SameDist.trans_same {f g h : R → Ω} (hfg : SameDist f g) (hgh : SameDist g h) :
    SameDist f h := by
  intro v
  rw [hfg.count_eq, hgh.count_eq]

/-- Two constant observations on one non-empty sample space have the same distribution only when
they are equal. -/
theorem SameDist.eq_of_const [Nonempty R] {v v' : Ω}
    (h : SameDist (fun _ : R => v) (fun _ : R => v')) : v = v' := by
  obtain ⟨e, he⟩ := h.exists_equiv
  exact (he (Classical.arbitrary R)).symm

/-! ### Simulation on a domain -/

/-- Simulation for the inputs in the domain `D` only: the distribution of `obs x` for `x` in `D`
depends only on the shares in `S`. -/
def SimulatableOn (D : Set (ι → Fin n → V)) (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, AgreeOn S x x' → SameDist (obs x) (obs x')

instance SimulatableOn.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Ω] (D : Set (ι → Fin n → V)) [DecidablePred (· ∈ D)]
    (obs : (ι → Fin n → V) → R → Ω) (S : ι → Finset (Fin n)) :
    Decidable (SimulatableOn D obs S) :=
  decidable_of_iff (∀ x x', x ∈ D → x' ∈ D → AgreeOn S x x' → SameDist (obs x) (obs x'))
    ⟨fun h x hx x' hx' => h x x' hx hx', fun h x x' hx hx' => h x hx x' hx'⟩

/-- Simulation on the full domain is the notion `Simulatable`. -/
theorem simulatableOn_univ {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)} :
    SimulatableOn Set.univ obs S ↔ Simulatable obs S :=
  ⟨fun h x x' => h x trivial x' trivial, fun h x _ x' _ => h x x'⟩

/-- Simulation on the full domain gives simulation on each domain. -/
theorem Simulatable.simulatableOn {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : Simulatable obs S) (D : Set (ι → Fin n → V)) : SimulatableOn D obs S :=
  fun x _ x' _ => h x x'

/-- The intersection lemma on a domain `D`. The hypothesis `hD` tells that `D` contains an input
between each two inputs that agree on the intersection. -/
theorem SimulatableOn.inter_of_between {D : Set (ι → Fin n → V)}
    {obs : (ι → Fin n → V) → R → Ω} {S₁ S₂ : ι → Finset (Fin n)}
    (h₁ : SimulatableOn D obs S₁) (h₂ : SimulatableOn D obs S₂)
    (hD : ∀ x ∈ D, ∀ x' ∈ D, AgreeOn (fun i => S₁ i ∩ S₂ i) x x' →
      ∃ y ∈ D, AgreeOn S₁ x y ∧ AgreeOn S₂ y x') :
    SimulatableOn D obs fun i => S₁ i ∩ S₂ i := by
  intro x hx x' hx' h
  obtain ⟨y, hy, hxy, hyx⟩ := hD x hx x' hx' h
  exact (h₁ x hx y hy hxy).trans_same (h₂ y hy x' hx' hyx)

/-- **The intersection lemma.** An observation that is simulatable from two sets of input shares
is simulatable from their intersection. The index type `ι` of the inputs is arbitrary. -/
theorem Simulatable.inter {obs : (ι → Fin n → V) → R → Ω} {S₁ S₂ : ι → Finset (Fin n)}
    (h₁ : Simulatable obs S₁) (h₂ : Simulatable obs S₂) :
    Simulatable obs fun i => S₁ i ∩ S₂ i :=
  fun x x' h => (h₁ x _ (agreeOn_mix_left S₁ x x')).trans_same (h₂ _ x' (agreeOn_mix_right h))

/-! ### The least simulation set -/

/-- The observation depends on share `j` of input `i`: a change of this share alone can change the
distribution of the observation. -/
def DependsOnShare (obs : (ι → Fin n → V) → R → Ω) (i : ι) (j : Fin n) : Prop :=
  ∃ x x', (∀ i' j', (i', j') ≠ (i, j) → x i' j' = x' i' j') ∧ ¬ SameDist (obs x) (obs x')

instance DependsOnShare.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Ω] (obs : (ι → Fin n → V) → R → Ω) (i : ι) (j : Fin n) :
    Decidable (DependsOnShare obs i j) := by
  unfold DependsOnShare
  infer_instance

open Classical in
/-- The shares on which the observation depends. For a finite number of inputs, this is the least
simulation set. See `simulatable_iff_simSupport_subset`. -/
noncomputable def simSupport (obs : (ι → Fin n → V) → R → Ω) (i : ι) : Finset (Fin n) :=
  Finset.univ.filter (DependsOnShare obs i)

@[simp]
theorem mem_simSupport {obs : (ι → Fin n → V) → R → Ω} {i : ι} {j : Fin n} :
    j ∈ simSupport obs i ↔ DependsOnShare obs i j := by
  simp [simSupport]

/-- Each simulation set contains the shares on which the observation depends. -/
theorem Simulatable.simSupport_subset {obs : (ι → Fin n → V) → R → Ω}
    {S : ι → Finset (Fin n)} (h : Simulatable obs S) (i : ι) : simSupport obs i ⊆ S i := by
  intro j hj
  obtain ⟨x, x', hx, hne⟩ := mem_simSupport.mp hj
  by_contra hjS
  exact hne (h x x' fun i' j' hj' => hx i' j' fun e => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hjS hj')

/-- An observation is simulatable from the shares on which it depends. The number of inputs must
be finite. -/
theorem simulatable_simSupport [Finite ι] (obs : (ι → Fin n → V) → R → Ω) :
    Simulatable obs (simSupport obs) := by
  classical
  have := Fintype.ofFinite ι
  -- Change the shares outside the support one after the other.
  have step (F : Finset (ι × Fin n)) : (∀ p ∈ F, ¬ DependsOnShare obs p.1 p.2) →
      ∀ x x', (∀ i j, (i, j) ∉ F → x i j = x' i j) → SameDist (obs x) (obs x') := by
    induction F using Finset.induction_on with
    | empty =>
      intro _ x x' h
      rw [show x = x' from funext fun i => funext fun j => h i j (Finset.notMem_empty _)]
    | insert p F _ ih =>
      intro hF x x' h
      let y : ι → Fin n → V := fun i j => if (i, j) = p then x' i j else x i j
      have hxy : SameDist (obs x) (obs y) := by
        by_contra hne
        exact hF p (Finset.mem_insert_self _ _)
          ⟨x, y, fun i j hij => (ite_eq_right hij).symm, hne⟩
      refine hxy.trans_same (ih (fun q hq => hF q (Finset.mem_insert_of_mem hq)) y x' ?_)
      intro i j hij
      by_cases hp : (i, j) = p
      · exact ite_eq_left hp
      · exact (ite_eq_right hp).trans (h i j (by simp [hp, hij]))
  intro x x' hx
  refine step (Finset.univ.filter fun p => ¬ DependsOnShare obs p.1 p.2) (by simp) x x' ?_
  intro i j hij
  exact hx i j (by simpa using hij)

/-- **The least simulation set.** For a finite number of inputs, an observation is simulatable from
`S` if and only if `S` contains the shares on which the observation depends. -/
theorem simulatable_iff_simSupport_subset [Finite ι] {obs : (ι → Fin n → V) → R → Ω}
    {S : ι → Finset (Fin n)} : Simulatable obs S ↔ ∀ i, simSupport obs i ⊆ S i :=
  ⟨fun h => h.simSupport_subset, fun h => (simulatable_simSupport obs).mono h⟩

/-- For a finite number of inputs, each observation has a least simulation set. -/
theorem exists_isLeast_simulatable [Finite ι] (obs : (ι → Fin n → V) → R → Ω) :
    ∃ S, IsLeast {S : ι → Finset (Fin n) | Simulatable obs S} S :=
  ⟨simSupport obs, simulatable_simSupport obs, fun _ h i => h.simSupport_subset i⟩

open Classical in
/-- An observation that does not depend on share `j` of input `i` is simulatable from all other
shares. The index type of the inputs is arbitrary. -/
theorem simulatable_of_not_dependsOnShare {obs : (ι → Fin n → V) → R → Ω} {i : ι} {j : Fin n}
    (h : ¬ DependsOnShare obs i j) :
    Simulatable obs fun i' => Finset.univ.filter fun j' => (i', j') ≠ (i, j) := by
  intro x x' hx
  by_contra hne
  exact h ⟨x, x', fun i' j' hij => hx i' j' (by simpa using hij), hne⟩

/-- For each index type of the inputs, a least simulation set is equal to the set of the shares on
which the observation depends, if it exists. -/
theorem eq_simSupport_of_isLeast {obs : (ι → Fin n → V) → R → Ω} {S : ι → Finset (Fin n)}
    (h : IsLeast {S : ι → Finset (Fin n) | Simulatable obs S} S) : S = simSupport obs := by
  funext i
  refine Finset.Subset.antisymm (fun j hj => ?_) (h.1.simSupport_subset i)
  by_contra hd
  have := h.2 (simulatable_of_not_dependsOnShare (mt mem_simSupport.mpr hd)) i hj
  simp at this

end

/-- For an infinite number of inputs, an observation can depend on no single share and also not be
simulatable from the empty set. The observation in the proof tells whether all inputs but a finite
number of them are `true`. -/
theorem exists_simSupport_empty_not_simulatable :
    ∃ obs : (ℕ → Fin 1 → Bool) → Unit → Bool,
      simSupport obs = (fun _ => ∅) ∧ ¬ Simulatable obs (fun _ => ∅) := by
  classical
  refine ⟨fun x _ => decide (∃ N, ∀ l, N ≤ l → x l 0 = true), ?_, ?_⟩
  · funext i
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨x, x', hx, hne⟩ := mem_simSupport.mp hj
    have key : ∀ y y' : ℕ → Fin 1 → Bool, (∀ i' j', (i', j') ≠ (i, j) → y i' j' = y' i' j') →
        (∃ N, ∀ l, N ≤ l → y l 0 = true) → ∃ N, ∀ l, N ≤ l → y' l 0 = true := by
      rintro y y' hy ⟨N, hN⟩
      refine ⟨max N (i + 1), fun l hl => ?_⟩
      rw [← hy l 0 (fun e => by have := congrArg Prod.fst e; simp at this; omega)]
      exact hN l (by omega)
    apply hne
    have he : (∃ N, ∀ l, N ≤ l → x l 0 = true) = ∃ N, ∀ l, N ≤ l → x' l 0 = true :=
      propext ⟨key x x' hx, key x' x fun i' j' h => (hx i' j' h).symm⟩
    simp only [he]
    exact SameDist.refl _
  · intro h
    have e := (h (fun _ _ => true) (fun _ _ => false) (fun i j hj => by simp at hj)).eq_of_const
    obtain ⟨N, hN⟩ := (decide_eq_decide.mp e).mp ⟨0, fun _ _ => rfl⟩
    simpa using hN N le_rfl

/-- For an infinite number of inputs, an observation exists that has no least simulation set. Thus
the hypothesis `[Finite ι]` of `exists_isLeast_simulatable` is necessary. Other observations with an
infinite number of inputs, for example the constant ones, have a least simulation set. -/
theorem exists_not_exists_isLeast_simulatable :
    ∃ obs : (ℕ → Fin 1 → Bool) → Unit → Bool,
      ¬ ∃ S, IsLeast {S : ℕ → Finset (Fin 1) | Simulatable obs S} S := by
  obtain ⟨obs, he, hn⟩ := exists_simSupport_empty_not_simulatable
  refine ⟨obs, fun ⟨S, hS⟩ => hn ?_⟩
  rw [← he, ← eq_simSupport_of_isLeast hS]
  exact hS.1

/-! ### The notions as bounds on the least simulation set -/

section Notions

variable [Fintype R] [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
/-- More probes give a larger least simulation set. -/
theorem simSupport_obs_mono [Finite ι] (G : Gadget ι κ nI nO V R W) {P Q : Finset W}
    (h : P ⊆ Q) (i : ι) : simSupport (G.obs P) i ⊆ simSupport (G.obs Q) i :=
  ((simulatable_simSupport (G.obs Q)).restrict_obs h).simSupport_subset i

omit [DecidableEq W] in
/-- For a finite number of inputs, non-interference is a bound for each input on the least
simulation set of each probe set `P`. The bound is `|P|`. -/
theorem isNI_iff_card_simSupport [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsNI G t ↔ ∀ P : Finset W, P.card ≤ t → ∀ i, (simSupport (G.obs P) i).card ≤ P.card := by
  refine ⟨fun h P hP i => ?_, fun h P hP => ⟨_, h P hP, simulatable_simSupport _⟩⟩
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (Finset.card_le_card (hs.simSupport_subset i)).trans (hS i)

/-- For a finite number of inputs, strong non-interference is a bound for each input on the least
simulation set of the probes `P` together with the output shares `O`. The bound is `|P|`. The output
shares in `O` do not increase it. -/
theorem isSNI_iff_card_simSupport [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsSNI G t ↔ ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
      ∀ i, (simSupport (G.obs (P ∪ G.outWires O)) i).card ≤ P.card := by
  refine ⟨fun h P O hP i => ?_, fun h P O hP => ⟨_, h P O hP, simulatable_simSupport _⟩⟩
  obtain ⟨S, hS, hs⟩ := h P O hP
  exact (Finset.card_le_card (hs.simSupport_subset i)).trans (hS i)

/-- For a finite number of inputs and of outputs, probe-isolating non-interference is a bound on the
union of the least simulation sets of all inputs. The share indices in the set `A` of the output
indices do not count. The bound is `|P|`. -/
theorem isPINI_iff_card_simSupport [Fintype ι] [Fintype κ] {G : Gadget ι κ n n V R W} {t : ℕ} :
    IsPINI G t ↔ ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
      ((Finset.univ.biUnion (simSupport (G.obs (P ∪ G.outWiresAt A)))) \ A).card ≤ P.card := by
  constructor
  · intro h P A hP
    obtain ⟨B, hB, hs⟩ := h P A hP
    refine (Finset.card_le_card ?_).trans hB
    intro j hj
    obtain ⟨hj, hA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i, _, hj⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_union.mp (hs.simSupport_subset i hj)).resolve_left hA
  · intro h P A hP
    refine ⟨_, h P A hP, (simulatable_simSupport _).mono fun i j hj => ?_⟩
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩)

end Notions

/-! ### The sharings of one fixed secret -/

/-- The inputs that are sharings of the fixed secrets `s`. -/
def secretDomain (enc : Encoding n V) (s : ι → V) : Set (ι → Fin n → V) :=
  {x | ∀ i, enc.decode (x i) = s i}

instance secretDomain.decidable [Fintype ι] [DecidableEq V] (enc : Encoding n V) (s : ι → V) :
    DecidablePred (· ∈ secretDomain enc s) :=
  fun x => decidable_of_iff (∀ i, enc.decode (x i) = s i) Iff.rfl

/-- For the sharings of one fixed secret for each input, the intersection lemma is true under two
conditions: the encoding is solvable, and each input has a share that is in neither of the two sets.
This share corrects the secret of the mixed input.

Without the first condition, the statement is false. An example: three shares on bits, and the
secret is `x 0 ⊕ x 1`. For the secret zero, share 0 is equal to share 1. Thus the sets `{0}` and
`{1}` each simulate a probe on share 0, and the empty set does not, although share 2 is in neither
set. The test module `MaskingTest.Security.Folklore.Checks` evaluates this example. -/
theorem SimulatableOn.inter_of_free [Fintype R] [DecidableEq Ω] {enc : Encoding n V}
    (henc : enc.IsSolvable) {s : ι → V} {obs : (ι → Fin n → V) → R → Ω}
    {S₁ S₂ : ι → Finset (Fin n)} (h₁ : SimulatableOn (secretDomain enc s) obs S₁)
    (h₂ : SimulatableOn (secretDomain enc s) obs S₂) (hfree : ∀ i, ∃ j, j ∉ S₁ i ∧ j ∉ S₂ i) :
    SimulatableOn (secretDomain enc s) obs fun i => S₁ i ∩ S₂ i := by
  refine h₁.inter_of_between h₂ fun x _ x' _ hx => ?_
  choose j hj₁ hj₂ using hfree
  choose v hv using fun i => henc (mix S₁ x x' i) (j i) (s i)
  refine ⟨fun i => Function.update (mix S₁ x x' i) (j i) (v i), hv, ?_, ?_⟩
  · intro i l hl
    have hne : l ≠ j i := fun e => hj₁ i (e ▸ hl)
    simpa only [Function.update_of_ne hne] using agreeOn_mix_left S₁ x x' i l hl
  · intro i l hl
    have hne : l ≠ j i := fun e => hj₂ i (e ▸ hl)
    simpa only [Function.update_of_ne hne] using agreeOn_mix_right hx i l hl

/-- For a solvable encoding and the sharings of one fixed secret for each input, the intersection
lemma is true if `|S₁ i| + |S₂ i| < n` for each input `i`. This condition is sufficient. It gives a
share of each input that is in neither set. -/
theorem SimulatableOn.inter_of_card [Fintype R] [DecidableEq Ω] {enc : Encoding n V}
    (henc : enc.IsSolvable) {s : ι → V} {obs : (ι → Fin n → V) → R → Ω}
    {S₁ S₂ : ι → Finset (Fin n)} (h₁ : SimulatableOn (secretDomain enc s) obs S₁)
    (h₂ : SimulatableOn (secretDomain enc s) obs S₂)
    (hcard : ∀ i, (S₁ i).card + (S₂ i).card < n) :
    SimulatableOn (secretDomain enc s) obs fun i => S₁ i ∩ S₂ i := by
  refine h₁.inter_of_free henc h₂ fun i => ?_
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S₁ i ∪ S₂ i).card < (Finset.univ : Finset (Fin n)).card by
      simpa using (Finset.card_union_le _ _).trans_lt (hcard i))
  exact ⟨j, by simpa using hj⟩

/-- **The intersection lemma is false for the Boolean sharings of one fixed secret.**
The observation is a probe on share 0 of a selected input `i`. It is a function of share 0. For a
fixed secret, it is also a function of all other shares. But it is not constant.
The statement holds for each secret, for each number of shares that is at least two, and for each
word size that is at least one. -/
theorem not_simulatableOn_inter (n k : ℕ) (hk : 1 ≤ k) (s : ι → BitVec k) (i : ι) :
    SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0}) ∧
      SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0}ᶜ) ∧
      ¬ SimulatableOn (secretDomain (xorEncoding (n + 2) k) s)
        ((Gadget.wiring ι (n + 2) (BitVec k)).wire (i, 0)) (fun _ => {0} ∩ {0}ᶜ) := by
  have solvable := xorEncoding_isSolvable (n + 2) k
  refine ⟨?_, ?_, ?_⟩
  · intro x _ x' _ h
    change SameDist (fun _ => x i 0) (fun _ => x' i 0)
    rw [h i 0 (by simp)]
  · intro x hx x' hx' h
    change SameDist (fun _ => x i 0) (fun _ => x' i 0)
    have e : xorSum (x i) = xorSum (x' i) := (hx i).trans (hx' i).symm
    rw [xorSum_succ, xorSum_succ (x' i), show (fun j : Fin (n + 1) => x i j.succ) =
      fun j => x' i j.succ from funext fun j => h i j.succ (by simp)] at e
    rw [(BitVec.xor_left_inj _).mp e]
  · intro h
    -- For each value `v`, a sharing exists that has the value `v` in share 0.
    have pick (v : BitVec k) : ∃ x ∈ secretDomain (xorEncoding (n + 2) k) s, x i 0 = v := by
      choose u hu using fun l => solvable (fun _ => v) 1 (s l)
      exact ⟨fun l => Function.update (fun _ => v) 1 (u l), hu,
        Function.update_of_ne (by simp) _ _⟩
    obtain ⟨x, hx, hx₀⟩ := pick 0
    obtain ⟨x', hx', hx₀'⟩ := pick 1
    have e : SameDist (fun _ : PUnit => x i 0) (fun _ : PUnit => x' i 0) :=
      h x hx x' hx' fun l j hj => by simp at hj
    have e := e.eq_of_const
    rw [hx₀, hx₀'] at e
    exact one_ne_zero_bitVec hk e.symm

/-- **The exact condition for one input with Boolean masking and one fixed secret.** The
intersection lemma holds for each observation if and only if a share is in neither of the two sets,
or one set contains the other.

In all other cases, the two sets contain all shares together, and each set has a share that the
other set does not have. Then the XOR of the shares that are not in `S₂` is a function of the shares
in `S₁`. For the fixed secret, it is also a function of the shares in `S₂`. But it is not a function
of the shares in `S₁ ∩ S₂`. -/
theorem forall_simulatableOn_inter_iff {k : ℕ} (hk : 1 ≤ k) (s : BitVec k)
    (S₁ S₂ : Finset (Fin n)) :
    (∀ obs : (Unit → Fin n → BitVec k) → Unit → BitVec k,
      SimulatableOn (secretDomain (xorEncoding n k) fun _ => s) obs (fun _ => S₁) →
      SimulatableOn (secretDomain (xorEncoding n k) fun _ => s) obs (fun _ => S₂) →
      SimulatableOn (secretDomain (xorEncoding n k) fun _ => s) obs fun _ => S₁ ∩ S₂) ↔
      (∃ j, j ∉ S₁ ∧ j ∉ S₂) ∨ S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨hcov, h₁₂, h₂₁⟩ := hne
    obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp h₁₂
    obtain ⟨b, hb₂, hb₁⟩ := Finset.not_subset.mp h₂₁
    have hab : b ≠ a := fun e => ha₂ (e ▸ hb₂)
    -- The observation is the XOR of the shares that are not in `S₂`.
    let part (x : Fin n → BitVec k) : BitVec k := xorSum fun j => if j ∈ S₂ then 0 else x j
    let rest (x : Fin n → BitVec k) : BitVec k := xorSum fun j => if j ∈ S₂ then x j else 0
    have hsplit (x : Fin n → BitVec k) : part x ^^^ rest x = xorSum x := by
      change xorSum _ ^^^ xorSum _ = _
      rw [← xorSum_xor]
      refine congrArg xorSum (funext fun j => ?_)
      by_cases hj : j ∈ S₂ <;> simp [hj]
    have spec := h (fun x _ => part (x ())) ?_ ?_
    · -- Two sharings of `s` that differ at the shares `a` and `b` only.
      let x : Unit → Fin n → BitVec k := fun _ => Function.update (fun _ => 0) a s
      let x' : Unit → Fin n → BitVec k := fun _ =>
        Function.update (Function.update (fun _ => 0) a (s ^^^ 1)) b 1
      have hx : x ∈ secretDomain (xorEncoding n k) fun _ => s := fun _ => xorSum_update_zero a s
      have hx' : x' ∈ secretDomain (xorEncoding n k) fun _ => s := by
        intro _
        change xorSum (Function.update _ b 1) = s
        rw [xorSum_update, xorSum_update_zero, Function.update_of_ne hab, zero_xor_word,
          BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have hagree : AgreeOn (fun _ => S₁ ∩ S₂) x x' := by
        intro _ j hj
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_inter.mp hj
        have hja : j ≠ a := fun e => ha₂ (e ▸ hj₂)
        have hjb : j ≠ b := fun e => hb₁ (e ▸ hj₁)
        simp [x, x', hja, hjb]
      have e : part (x ()) = part (x' ()) := (spec x hx x' hx' hagree).eq_of_const
      have hp (v : BitVec k) (y : Fin n → BitVec k) (hya : y a = v)
          (hy : ∀ j, j ∉ S₂ → j ≠ a → y j = 0) : part y = v := by
        rw [← xorSum_update_zero a v]
        refine congrArg xorSum (funext fun j => ?_)
        by_cases hja : j = a
        · subst hja
          simp [ha₂, hya]
        · by_cases hj : j ∈ S₂
          · simp [hj, hja]
          · simp [hj, hja, hy j hj hja]
      rw [hp s (x ()) (Function.update_self _ _ _) fun j _ hja => Function.update_of_ne hja _ _,
        hp (s ^^^ 1) (x' ()) ?_ ?_] at e
      · refine one_ne_zero_bitVec hk ?_
        have e := congrArg (s ^^^ ·) e
        simpa [← BitVec.xor_assoc] using e.symm
      · exact (Function.update_of_ne hab.symm _ _).trans (Function.update_self _ _ _)
      · intro j hj hja
        have hjb : j ≠ b := fun e => hj (e ▸ hb₂)
        exact (Function.update_of_ne hjb _ _).trans (Function.update_of_ne hja _ _)
    · intro x _ x' _ hx
      have e : part (x ()) = part (x' ()) := by
        refine congrArg xorSum (funext fun j => ?_)
        by_cases hj : j ∈ S₂
        · simp [hj]
        · have hj₁ : j ∈ S₁ := by
            by_contra hj₁
            exact hj (hcov j hj₁)
          simp [hj, hx () j hj₁]
      simp only [e]
      exact SameDist.refl _
    · intro x hx x' hx' hxx
      have hr : rest (x ()) = rest (x' ()) := by
        refine congrArg xorSum (funext fun j => ?_)
        by_cases hj : j ∈ S₂
        · simp [hj, hxx () j hj]
        · simp [hj]
      have e : part (x ()) = part (x' ()) := by
        have h := (hsplit (x ())).trans (((hx ()).trans (hx' ()).symm).trans (hsplit (x' ())).symm)
        rw [hr] at h
        exact (BitVec.xor_left_inj _).mp h
      simp only [e]
      exact SameDist.refl _
  · rintro (⟨j, hj⟩ | h | h) obs h₁ h₂
    · exact h₁.inter_of_free (xorEncoding_isSolvable n k) h₂ fun _ => ⟨j, hj⟩
    · rwa [Finset.inter_eq_left.mpr h]
    · rwa [Finset.inter_eq_right.mpr h]

end Masking
