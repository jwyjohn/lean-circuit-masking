/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition
public import Masking.Robust.Circuit

/-!
# Composition in the robust probing model

The extension map of a gadget stays inside the gadget. In a composition, the inputs of the second
gadget are the outputs of the first gadget. These wires can have glitches. Thus an extended probe
in the second gadget can go through an input wire into the first gadget. The extension map
`Masking.compExt` includes this effect for the input wires that a map `src` marks.

The theorems of this file show that the notions for the two separate gadgets are sufficient for
the composition with this effect.

## The marks of the input wires

The caller supplies the map `src`. The condition `Masking.Gadget.IsInputMap` says that each mark is
correct. It does not say that each input wire has a mark. For example, the map `fun _ => none`
obeys it for each gadget. With this map, `compExt` does not go into the first gadget. Thus the
meaning of a composition theorem depends on `src`. For a circuit, use
`Masking.RegisterCircuit.inputSrc`. This map marks each circuit input that has a share as its
source.

## Main definitions

* `Masking.Gadget.IsInputMap G src`: each mark of `src` is correct. If `src w = some (i, j)`, the
  wire `w` carries share `j` of input `i`.
* `Masking.compExt G₁ ext₁ ext₂ src`: the extension map of the composition `G₂.comp G₁`.
  If an extended probe in `G₂` observes a marked input wire, it observes the extended probe on the
  related output share of `G₁`.
* `Masking.parExt ext₁ ext₂`: the extension map of the parallel composition.
* `Masking.RegisterCircuit.inputSrc`: the input map of a circuit.

## Main statements

The sequential composition theorems need `G₁.IsExtension ext₁` and `G₂.IsInputMap src`. In each
composition, the two gadgets use independent randomness.

* `Masking.Simulatable.comp_ext`: the composition of two simulations, with glitches between the
  two gadgets. This is the common step of all sequential composition theorems of this file.
* `Masking.IsRobustPINI.comp`: robust PINI is closed under sequential composition through any
  number of sharings.
* `Masking.IsRobustPINI.par`, `Masking.IsRobustPINI.mapInputs`,
  `Masking.IsRobustPINI.comapOutputs`: robust PINI is closed under parallel composition, fan-out,
  and a selection of the outputs.
* `Masking.IsRobustNI.comp`, `Masking.IsRobustSNI.comp_isRobustNI`: the statements for robust NI
  and robust SNI. They need exactly one sharing between the two gadgets (`Unique κ`).
* `Masking.Gadget.IsExtension.comp`, `Masking.Gadget.IsInputMap.comp` and the related statements:
  the hypotheses of the theorems are closed under composition. Thus the theorems apply to a
  composition of more than two gadgets.

## Relation to the literature

Lemma 1 of Cassiers and Standaert states the composition of simulations in the glitch-robust
model, for gadgets with no glitches on the inputs. The source gives no proof of this lemma.
`Masking.Simulatable.comp_ext` is a form of this lemma for two gadgets. The proof in this file is
our own proof. Its main step is `Masking.Simulatable.mem_of_input`: if a simulation from the
shares `T` includes a marked input wire, the share on this wire is in `T`. This step needs a
nonempty type of random values and two different values in `V`. The other cases have a direct
proof.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Definition 16 and Lemma 1.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {nI nM nO n : ℕ} {V R R₁ R₂ W W₁ W₂ : Type*}

/-! ### Input maps -/

/-- Each mark of the map `src` is correct: if `src w = some (i, j)`, the wire `w` carries share `j`
of input `i`. The condition does not say that each input wire has a mark. -/
def Gadget.IsInputMap (G : Gadget ι κ nI nO V R W) (src : W → Option (ι × Fin nI)) : Prop :=
  ∀ w i j, src w = some (i, j) → ∀ x r, G.wire w x r = x i j

/-- If the observation on `Q` is simulatable from the shares in `T`, and `Q` contains a marked input
wire, the share on this wire is in `T`. The type of random values must be nonempty, and `V` must
have two different values. If `V` has one value only, each observation is simulatable from the
empty set. -/
theorem Simulatable.mem_of_input [Fintype R] [Nonempty R] [DecidableEq V] [Nontrivial V]
    {G : Gadget ι κ nI nO V R W} {src : W → Option (ι × Fin nI)} (hsrc : G.IsInputMap src)
    {Q : Finset W} {T : ι → Finset (Fin nI)} (hs : Simulatable (G.obs Q) T) {w : W} (hw : w ∈ Q)
    {i : ι} {j : Fin nI} (h : src w = some (i, j)) : j ∈ T i := by
  classical
  by_contra hj
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let x : ι → Fin nI → V := fun _ _ => a
  let x' : ι → Fin nI → V := fun i' j' => if i' = i ∧ j' = j then b else a
  have hx : AgreeOn T x x' := by
    intro i' j' hj'
    have : ¬ (i' = i ∧ j' = j) := by
      rintro ⟨rfl, rfl⟩
      exact hj hj'
    simp [x, x', this]
  obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
  have hr := congrFun (he (Classical.arbitrary R)) ⟨w, hw⟩
  simp only [Gadget.obs_apply, hsrc w i j h] at hr
  exact hab (by simpa [x, x'] using hr.symm)

/-! ### The extension map of a composition -/

section Ext

variable [DecidableEq W₁] [DecidableEq W₂]

/-- The extension map of the composition `G₂.comp G₁`. A probe on a wire of `G₁` observes its
extended probe in `G₁`. A probe on a wire of `G₂` observes its extended probe in `G₂`, but each
input wire of `G₂` with a mark in `src` is replaced by the extended probe on the related output
share of `G₁`. An input wire without a mark stays in the observation. -/
def compExt (G₁ : Gadget ι κ nI nM V R₁ W₁) (ext₁ : W₁ → Finset W₁) (ext₂ : W₂ → Finset W₂)
    (src : W₂ → Option (κ × Fin nM)) : W₁ ⊕ W₂ → Finset (W₁ ⊕ W₂)
  | .inl w => (ext₁ w).image .inl
  | .inr w => (ext₂ w).biUnion fun v =>
      match src v with
      | none => {.inr v}
      | some p => (ext₁ (G₁.out p.1 p.2)).image .inl

/-- The extension map of a parallel composition. -/
def parExt (ext₁ : W₁ → Finset W₁) (ext₂ : W₂ → Finset W₂) : W₁ ⊕ W₂ → Finset (W₁ ⊕ W₂)
  | .inl w => (ext₁ w).image .inl
  | .inr w => (ext₂ w).image .inr

variable {ext₁ : W₁ → Finset W₁} {ext₂ : W₂ → Finset W₂}

/-- A wire of `G₂` in an extended probe that has no mark stays in the extended probe of the
composition. -/
theorem inr_mem_compExt {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)}
    {w v : W₂} (hv : v ∈ ext₂ w) (h : src v = none) :
    .inr v ∈ compExt G₁ ext₁ ext₂ src (.inr w) :=
  Finset.mem_biUnion.mpr ⟨v, hv, by simp [h]⟩

/-- A marked input wire of `G₂` in an extended probe gives the extended probe on the related output
share of `G₁`. -/
theorem inl_mem_compExt {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)}
    {w v : W₂} (hv : v ∈ ext₂ w) {k : κ} {j : Fin nM} (h : src v = some (k, j)) {u : W₁}
    (hu : u ∈ ext₁ (G₁.out k j)) : .inl u ∈ compExt G₁ ext₁ ext₂ src (.inr w) :=
  Finset.mem_biUnion.mpr ⟨v, hv, by simpa [h] using hu⟩

/-! ### Closure of the hypotheses -/

namespace Gadget

omit [DecidableEq W₁] [DecidableEq W₂] in
/-- The input wires of a composition are the input wires of the first gadget. -/
theorem IsInputMap.comp {G₁ : Gadget ι κ nI nM V R₁ W₁} {src₁ : W₁ → Option (ι × Fin nI)}
    (h : G₁.IsInputMap src₁) (G₂ : Gadget κ μ nM nO V R₂ W₂) :
    (G₂.comp G₁).IsInputMap (Sum.elim src₁ fun _ => none) := by
  rintro (w | w) i j hw x r
  · exact h w i j hw x r.1
  · exact absurd hw (by simp)

omit [DecidableEq W₁] [DecidableEq W₂] in
/-- The input wires of a parallel composition are the input wires of the two gadgets. -/
theorem IsInputMap.par {ι₁ ι₂ κ₁ κ₂ : Type*} {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {src₁ : W₁ → Option (ι₁ × Fin nI)}
    {src₂ : W₂ → Option (ι₂ × Fin nI)} (h₁ : G₁.IsInputMap src₁) (h₂ : G₂.IsInputMap src₂) :
    (G₁.par G₂).IsInputMap (Sum.elim (fun w => (src₁ w).map (Prod.map .inl id))
      fun w => (src₂ w).map (Prod.map .inr id)) := by
  rintro (w | w) i j hw x r
  · obtain ⟨⟨i', j'⟩, hp, he⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h₁ w i' j' hp _ r.1
  · obtain ⟨⟨i', j'⟩, hp, he⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h₂ w i' j' hp _ r.2

/-- The input map after a re-indexing of the inputs. -/
theorem IsInputMap.mapInputs {ι' : Type*} {G : Gadget ι κ nI nO V R W}
    {src : W → Option (ι × Fin nI)} (h : G.IsInputMap src) (f : ι → ι') :
    (G.mapInputs f).IsInputMap fun w => (src w).map (Prod.map f id) := by
  intro w i j hw x r
  obtain ⟨⟨i', j'⟩, hp, he⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h w i' j' hp _ r

/-- Each wire of the wiring gadget is an input wire. -/
theorem isInputMap_wiring (ι : Type*) (n : ℕ) (V : Type*) :
    (wiring ι n V).IsInputMap some := by
  rintro ⟨_, _⟩ i j hw x r
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
  rfl

/-- The extension property is closed under sequential composition. -/
theorem IsExtension.comp {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {src : W₂ → Option (κ × Fin nM)} (h₂ : G₂.IsExtension ext₂) (h₁ : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) : (G₂.comp G₁).IsExtension (compExt G₁ ext₁ ext₂ src) := by
  rintro (w | w) x x' r r' h v hv
  · rw [Finset.mem_singleton.mp hv]
    exact h₁ w x x' r.1 r'.1 (fun u hu => h (.inl u) (Finset.mem_image_of_mem _ hu)) w
      (Finset.mem_singleton_self w)
  · rw [Finset.mem_singleton.mp hv]
    refine h₂ w (G₁.output x r.1) (G₁.output x' r'.1) r.2 r'.2 (fun u hu => ?_) w
      (Finset.mem_singleton_self w)
    cases hp : src u with
    | none => exact h (.inr u) (inr_mem_compExt hu hp)
    | some p =>
      rw [hsrc u p.1 p.2 hp, hsrc u p.1 p.2 hp]
      exact h₁ (G₁.out p.1 p.2) x x' r.1 r'.1
        (fun z hz => h (.inl z) (inl_mem_compExt hu hp hz)) _ (Finset.mem_singleton_self _)

/-- The extension property is closed under parallel composition. -/
theorem IsExtension.par {ι₁ ι₂ κ₁ κ₂ : Type*} {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} (h₁ : G₁.IsExtension ext₁) (h₂ : G₂.IsExtension ext₂) :
    (G₁.par G₂).IsExtension (parExt ext₁ ext₂) := by
  rintro (w | w) x x' r r' h v hv
  · rw [Finset.mem_singleton.mp hv]
    exact h₁ w _ _ r.1 r'.1 (fun u hu => h (.inl u) (Finset.mem_image_of_mem _ hu)) w
      (Finset.mem_singleton_self w)
  · rw [Finset.mem_singleton.mp hv]
    exact h₂ w _ _ r.2 r'.2 (fun u hu => h (.inr u) (Finset.mem_image_of_mem _ hu)) w
      (Finset.mem_singleton_self w)

/-- The extension property is closed under a re-indexing of the inputs. -/
theorem IsExtension.mapInputs {ι' : Type*} {G : Gadget ι κ nI nO V R W} {ext : W → Finset W}
    (h : G.IsExtension ext) (f : ι → ι') : (G.mapInputs f).IsExtension ext :=
  fun w x x' r r' hq => h w (fun i => x (f i)) (fun i => x' (f i)) r r' hq

end Gadget

end Ext

/-! ### The composition of simulations -/

section Simulation

variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
variable {ext₁ : W₁ → Finset W₁} {ext₂ : W₂ → Finset W₂}

/-- The composition of two simulations, with glitches from the first gadget to the second gadget
through the marked input wires.

The conditions are:

* `hext`: each extended probe of the first gadget determines the value of its wire.
* `hsrc`: each mark of `src` is correct.
* `h₁`: the extended probes on `P₁` are simulatable from `S` in the first gadget.
* `h₂`: the extended probes on `P₂` are simulatable from `T` in the second gadget.
* `hm`: the set `P₁` contains each output share of the first gadget that is in `T`.
* `hP`: each probe of the composition is in `P₁` or in `P₂`.

Then the extended probes on `P` are simulatable from `S` in the composition. The two gadgets use
independent randomness. -/
theorem Simulatable.comp_ext {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {src : W₂ → Option (κ × Fin nM)} (hext : G₁.IsExtension ext₁) (hsrc : G₂.IsInputMap src)
    {P₁ : Finset W₁} {P₂ : Finset W₂} {S : ι → Finset (Fin nI)} {T : κ → Finset (Fin nM)}
    (h₁ : Simulatable (G₁.obs (P₁.biUnion ext₁)) S)
    (h₂ : Simulatable (G₂.obs (P₂.biUnion ext₂)) T)
    (hm : ∀ k j, j ∈ T k → G₁.out k j ∈ P₁) {P : Finset (W₁ ⊕ W₂)} (hP : P ⊆ P₁.disjSum P₂) :
    Simulatable ((G₂.comp G₁).obs (P.biUnion (compExt G₁ ext₁ ext₂ src))) S := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact simulatable_of_pointwise fun _ _ _ _ => funext fun _ => Subsingleton.elim _ _
  rcases isEmpty_or_nonempty R₂ with hR | hR
  · intro x x' _
    exact sameDist_of_equiv (Equiv.refl _) fun r => isEmptyElim r.2
  have h₁' : Simulatable (G₁.obs (P₁.biUnion ext₁ ∪ P₁)) S :=
    h₁.of_determines
      ((Gadget.Determines.of_subset (Finset.Subset.refl _)).union (hext.determines P₁))
  have hsub : P.biUnion (compExt G₁ ext₁ ext₂ src) ⊆
      (P₁.biUnion ext₁ ∪ P₁).disjSum (P₂.biUnion ext₂) := by
    intro v hv
    obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
    have hw := hP hw
    rcases w with w | w
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨w, Finset.inl_mem_disjSum.mp hw, hu⟩))
    · obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp hv
      have hu₂ : u ∈ P₂.biUnion ext₂ :=
        Finset.mem_biUnion.mpr ⟨w, Finset.inr_mem_disjSum.mp hw, hu⟩
      cases hp : src u with
      | none =>
        simp only [hp, Finset.mem_singleton] at hv
        rw [hv]
        exact Finset.inr_mem_disjSum.mpr hu₂
      | some p =>
        simp only [hp] at hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨_, hm p.1 p.2 (h₂.mem_of_input hsrc hu₂ hp), hz⟩))
  rw [← Finset.union_empty (P.biUnion _)]
  obtain ⟨hl, hr⟩ := Finset.subset_disjSum.mp hsub
  exact h₁'.comp_obs h₂ (fun k j hj => Finset.mem_union_right _ (hm k j hj)) hl hr
    (Finset.empty_subset _)

omit [Fintype R₁] [DecidableEq V] [DecidableEq W₂] [Fintype R₂] in
private theorem out_mem' [Fintype κ] (G : Gadget ι κ nI nM V R₁ W₁) {A : Finset (Fin nM)} (k : κ)
    {j : Fin nM} (hj : j ∈ A) : G.out k j ∈ G.outWiresAt A :=
  Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_univ k, hj⟩, rfl⟩

omit [Fintype R₁] [Fintype R₂] [DecidableEq V] in
private theorem probes_subset {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    (P : Finset (W₁ ⊕ W₂)) (O : Finset (μ × Fin nO)) (Q : Finset W₁) :
    P ∪ (G₂.comp G₁).outWires O ⊆ (P.toLeft ∪ Q).disjSum (P.toRight ∪ G₂.outWires O) := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · rcases w with w | w
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toLeft.mpr hw))
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toRight.mpr hw))
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

/-! ### Robust probe-isolating non-interference -/

/-- Robust probe-isolating non-interference is closed under sequential composition through any
number of sharings. In the two hypotheses, the extended probes stay inside each gadget. The
conclusion has the glitches that go from the outputs of `G₁` into `G₂` through the input wires that
`src` marks. The theorem needs that `ext₁` is an extension and that the marks are correct. -/
theorem IsRobustPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {src : W₂ → Option (κ × Fin n)} {t : ℕ}
    (h₂ : IsRobustPINI G₂ ext₂ t) (h₁ : IsRobustPINI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) :
    IsRobustPINI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t := by
  intro P A hP
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hu := Finset.card_union_le A B₂
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft (A ∪ B₂) (by omega)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans ((Nat.add_le_add hB₁ hB₂).trans_eq hc), ?_⟩
  refine (Simulatable.comp_ext hext hsrc hs₁ hs₂
    (fun k j hj => Finset.mem_union_right _ (out_mem' _ k hj)) (probes_subset P _ _)).mono ?_
  intro _ j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

/-- Robust probe-isolating non-interference is closed under parallel composition. -/
theorem IsRobustPINI.par {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {G₁ : Gadget ι₁ κ₁ n n V R₁ W₁} {G₂ : Gadget ι₂ κ₂ n n V R₂ W₂} {t : ℕ}
    (h₁ : IsRobustPINI G₁ ext₁ t) (h₂ : IsRobustPINI G₂ ext₂ t) :
    IsRobustPINI (G₁.par G₂) (parExt ext₁ ext₂) t := by
  intro P A hP
  obtain ⟨B₁, hB₁, hs₁⟩ := h₁ P.toLeft A
    ((Nat.add_le_add_right Finset.card_toLeft_le _).trans hP)
  obtain ⟨B₂, hB₂, hs₂⟩ := h₂ P.toRight A
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  refine ⟨B₁ ∪ B₂, (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hB₁ hB₂).trans_eq Finset.card_toLeft_add_card_toRight), ?_⟩
  have hsub : (P ∪ (G₁.par G₂).outWiresAt A).biUnion (parExt ext₁ ext₂) ⊆
      ((P.toLeft ∪ G₁.outWiresAt A).biUnion ext₁).disjSum
        ((P.toRight ∪ G₂.outWiresAt A).biUnion ext₂) := by
    intro v hv
    obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
    have hw' : w ∈ (P.toLeft ∪ G₁.outWiresAt A).disjSum (P.toRight ∪ G₂.outWiresAt A) := by
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases w with w | w
        · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toLeft.mpr hw))
        · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toRight.mpr hw))
      · obtain ⟨⟨k | k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
        · exact Finset.inl_mem_disjSum.mpr
            (Finset.mem_union_right _ (out_mem' G₁ k (Finset.mem_product.mp hj).2))
        · exact Finset.inr_mem_disjSum.mpr
            (Finset.mem_union_right _ (out_mem' G₂ k (Finset.mem_product.mp hj).2))
    rcases w with w | w
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_biUnion.mpr ⟨w, Finset.inl_mem_disjSum.mp hw', hu⟩)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_biUnion.mpr ⟨w, Finset.inr_mem_disjSum.mp hw', hu⟩)
  rw [← Finset.union_empty (Finset.biUnion _ _)]
  obtain ⟨hl, hr⟩ := Finset.subset_disjSum.mp hsub
  refine (hs₁.par_obs hs₂ hl hr (Finset.empty_subset _)).mono ?_
  rintro (i | i)
  · exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  · exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right

/-- Robust probe-isolating non-interference is closed under fan-out. -/
theorem IsRobustPINI.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ n n V R₁ W₁} {t : ℕ}
    (h : IsRobustPINI G ext₁ t) (f : ι → ι') : IsRobustPINI (G.mapInputs f) ext₁ t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  exact ⟨B, hB, fun x x' hx => hs (x ∘ f) (x' ∘ f) (fun i => hx (f i))⟩

/-- A selection of the outputs keeps robust probe-isolating non-interference. -/
theorem IsRobustPINI.comapOutputs {κ' : Type*} [Fintype κ] [Fintype κ']
    {G : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h : IsRobustPINI G ext₁ t) (f : κ' → κ) :
    IsRobustPINI (G.comapOutputs f) ext₁ t := by
  intro P A hP
  obtain ⟨B, hB, hs⟩ := h P A hP
  have he : (G.comapOutputs f).outWiresAt A ⊆ G.outWiresAt A := by
    intro w hw
    obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    exact out_mem' _ (f k) (Finset.mem_product.mp hj).2
  exact ⟨B, hB, hs.restrict_obs (Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.union_subset_union (Finset.Subset.refl _) he))⟩

/-! ### Robust non-interference through one sharing -/

private theorem IsRobustNI.comp_through_one [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)} {t : ℕ}
    (h₁ : IsRobustNI G₁ ext₁ t) (hext : G₁.IsExtension ext₁) (hsrc : G₂.IsInputMap src)
    (P : Finset (W₁ ⊕ W₂)) (hP : P.card ≤ t) (O : Finset (μ × Fin nO)) {T : κ → Finset (Fin nM)}
    (h₂ : Simulatable (G₂.obs ((P.toRight ∪ G₂.outWires O).biUnion ext₂)) T)
    (hT : ∀ i, (T i).card ≤ P.toRight.card) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧
      Simulatable ((G₂.comp G₁).obs
        ((P ∪ (G₂.comp G₁).outWires O).biUnion (compExt G₁ ext₁ ext₂ src))) S := by
  have ha : (G₁.outWiresAt (T default)).card ≤ P.toRight.card :=
    (G₁.card_outWiresAt_le _).trans (by simpa using hT default)
  have hc : (P.toLeft ∪ G₁.outWiresAt (T default)).card ≤ P.card :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left ha _).trans_eq Finset.card_toLeft_add_card_toRight)
  obtain ⟨S, hS, hs⟩ := h₁ _ (hc.trans hP)
  refine ⟨S, fun i => (hS i).trans hc,
    Simulatable.comp_ext hext hsrc hs h₂ ?_ (probes_subset P _ _)⟩
  intro k j hj
  rw [Subsingleton.elim k default] at hj ⊢
  exact Finset.mem_union_right _ (out_mem' _ _ hj)

/-- Robust non-interference is closed under sequential composition through exactly one sharing
(`Unique κ`). The extended probes go into `G₁` through the input wires that `src` marks. -/
theorem IsRobustNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)} {t : ℕ}
    (h₂ : IsRobustNI G₂ ext₂ t) (h₁ : IsRobustNI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) : IsRobustNI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t := by
  intro P hP
  obtain ⟨T, hT, hs⟩ := h₂ P.toRight (Finset.card_toRight_le.trans hP)
  have hs' : Simulatable (G₂.obs ((P.toRight ∪ G₂.outWires ∅).biUnion ext₂)) T := by
    rwa [Gadget.outWires, Finset.image_empty, Finset.union_empty]
  obtain ⟨S, hS, h⟩ := h₁.comp_through_one hext hsrc P hP ∅ hs' hT
  exact ⟨S, hS, h.restrict_obs
    (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)⟩

/-- A robust SNI gadget after a robust NI gadget gives a robust SNI gadget. The two gadgets have
exactly one sharing between them (`Unique κ`). The extended probes go into `G₁` through the input
wires that `src` marks. -/
theorem IsRobustSNI.comp_isRobustNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {src : W₂ → Option (κ × Fin nM)} {t : ℕ}
    (h₂ : IsRobustSNI G₂ ext₂ t) (h₁ : IsRobustNI G₁ ext₁ t) (hext : G₁.IsExtension ext₁)
    (hsrc : G₂.IsInputMap src) : IsRobustSNI (G₂.comp G₁) (compExt G₁ ext₁ ext₂ src) t := by
  intro P O hP
  obtain ⟨T, hT, hs⟩ := h₂ P.toRight O
    ((Nat.add_le_add_right Finset.card_toRight_le _).trans hP)
  exact h₁.comp_through_one hext hsrc P (by omega) O hs hT

end Simulation

/-! ### Circuits with registers -/

namespace RegisterCircuit

open Cslib.Circuits

variable {σ : Signature.{0}}

/-- The input map of a circuit. It marks each circuit input that has a share as its source. -/
def inputSrc (c : RegisterCircuit σ ι κ nI nO) :
    Option (Wire c.inputCount c.size) → Option (ι × Fin nI)
  | some (.input a) => (c.src a).getLeft?
  | _ => none

theorem isInputMap_inputSrc [Inhabited V] (c : RegisterCircuit σ ι κ nI nO)
    (I : Interpretation σ V) : (c.toGadget I).IsInputMap c.inputSrc := by
  rintro (_ | (a | g)) i j hw x r
  · exact absurd hw (by simp [inputSrc])
  · exact c.toGadget_wire_input_share I x r a (i, j) (Sum.getLeft?_eq_some_iff.mp hw)
  · exact absurd hw (by simp [inputSrc])

/-- The composition theorem for glitches: two circuits with registers that are glitch-robust PINI
give a glitch-robust PINI composition. In the two hypotheses, the extended probes stop at the
circuit inputs. In the conclusion, the extended probes go from the second circuit into the first
circuit through each circuit input that has a share as its source. -/
theorem isRobustPINI_comp [Inhabited V] [Fintype V] [DecidableEq V] [Fintype κ] [Fintype μ]
    {c₂ : RegisterCircuit σ κ μ n n} {c₁ : RegisterCircuit σ ι κ n n} {I : Interpretation σ V}
    {t : ℕ} (h₂ : IsRobustPINI (c₂.toGadget I) c₂.glitchExt t)
    (h₁ : IsRobustPINI (c₁.toGadget I) c₁.glitchExt t) :
    IsRobustPINI ((c₂.toGadget I).comp (c₁.toGadget I))
      (compExt (c₁.toGadget I) c₁.glitchExt c₂.glitchExt c₂.inputSrc) t :=
  h₂.comp h₁ (c₁.isExtension_glitchExt I) (c₂.isInputMap_inputSrc I)

end RegisterCircuit

end Masking
