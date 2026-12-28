/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition
public import Mathlib.Tactic.Choose

/-!
# Transfer of security notions along a map of wires

A circuit has many wires. A security proof is easier on a semantic gadget with structured wires
and structured random values. This file moves the result from the semantic gadget to the circuit.

## Main definitions

* `Masking.Gadget.Refines G G' e`: each wire of `G` has the function of some wire of `G'`, after
  the bijection `e` of the random values. The output shares agree.

## Main statements

* `Masking.Gadget.Refines.isNI`, `Masking.Gadget.Refines.isSNI`,
  `Masking.Gadget.Refines.isPINI`, `Masking.Gadget.Refines.implements`: the notions move from `G'`
  to `G`.
* `Masking.IsNI.sameDist_embedded`: equal distributions of the observed values when the input
  shares are the images of random shares under a map. The conversion from bits to `ZMod q` uses
  this statement.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R R' W W' : Type*}

/-- Each wire of `G` has the function of some wire of `G'`, after the bijection `e` of the
random values. The output shares agree. -/
structure Gadget.Refines (G : Gadget ι κ nI nO V R W) (G' : Gadget ι κ nI nO V R' W')
    (e : R ≃ R') : Prop where
  /-- The map of the wires. -/
  wire : ∀ w, ∃ w', ∀ x r, G.wire w x r = G'.wire w' x (e r)
  /-- The output shares agree. -/
  out : ∀ k j x r, G.wire (G.out k j) x r = G'.wire (G'.out k j) x (e r)

namespace Gadget.Refines

variable {G : Gadget ι κ nI nO V R W} {G' : Gadget ι κ nI nO V R' W'} {e : R ≃ R'}

theorem implements {encIn : Encoding nI V} {encOut : Encoding nO V} {f : (ι → V) → κ → V}
    (h : G.Refines G' e) (hG : Implements G' encIn encOut f) : Implements G encIn encOut f := by
  intro x r k
  rw [← hG x (e r) k]
  exact congrArg encOut.decode (funext fun j => h.out k j x r)

variable [Fintype R] [Fintype R'] [DecidableEq V]

/-- A simulation of the probes on `G'` gives a simulation of the probes on `G`. -/
theorem simulatable {P : Finset W} {P' : Finset W'} {S : ι → Finset (Fin nI)}
    (hP : ∀ w ∈ P, ∃ w' ∈ P', ∀ x r, G.wire w x r = G'.wire w' x (e r))
    (hs : Simulatable (G'.obs P') S) : Simulatable (G.obs P) S := by
  intro x y hxy
  obtain ⟨g, hg⟩ := (hs x y hxy).exists_equiv
  refine sameDist_of_equiv (e.trans (g.trans e.symm)) fun r => ?_
  funext w
  obtain ⟨w', hw', he⟩ := hP w.val w.property
  have h := congrFun (hg (e r)) ⟨w', hw'⟩
  simp only [Gadget.obs, Equiv.trans_apply, he, Equiv.apply_symm_apply] at h ⊢
  exact h

theorem isNI [DecidableEq W'] (h : G.Refines G' e) {t : ℕ} (hG : IsNI G' t) : IsNI G t := by
  choose f hf using h.wire
  intro P hP
  have hc : (P.image f).card ≤ P.card := Finset.card_image_le
  obtain ⟨S, hS, hs⟩ := hG (P.image f) (hc.trans hP)
  exact ⟨S, fun i => (hS i).trans hc,
    simulatable (fun w hw => ⟨f w, Finset.mem_image_of_mem f hw, hf w⟩) hs⟩

variable [DecidableEq W] [DecidableEq W']

omit [Fintype R] [Fintype R'] [DecidableEq V] in
private theorem cover (h : G.Refines G' e) {f : W → W'}
    (hf : ∀ w x r, G.wire w x r = G'.wire (f w) x (e r)) (P : Finset W)
    (O : Finset (κ × Fin nO)) : ∀ w ∈ P ∪ G.outWires O, ∃ w' ∈ P.image f ∪ G'.outWires O,
      ∀ x r, G.wire w x r = G'.wire w' x (e r) := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · exact ⟨f w, Finset.mem_union_left _ (Finset.mem_image_of_mem f hw), hf w⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨G'.out p.1 p.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
      h.out p.1 p.2⟩

omit [Fintype R] [Fintype R'] [DecidableEq V] in
/-- The probes on `G` move to probes on `G'`. The number of internal probes does not increase. -/
theorem exists_probes (h : G.Refines G' e) (P : Finset W) (O : Finset (κ × Fin nO)) :
    ∃ P' : Finset W', P'.card ≤ P.card ∧ ∀ w ∈ P ∪ G.outWires O, ∃ w' ∈ P' ∪ G'.outWires O,
      ∀ x r, G.wire w x r = G'.wire w' x (e r) := by
  choose f hf using h.wire
  exact ⟨P.image f, Finset.card_image_le, h.cover hf P O⟩

theorem isSNI (h : G.Refines G' e) {t : ℕ} (hG : IsSNI G' t) : IsSNI G t := by
  choose f hf using h.wire
  intro P O hP
  have hc : (P.image f).card ≤ P.card := Finset.card_image_le
  obtain ⟨S, hS, hs⟩ := hG (P.image f) O (by omega)
  exact ⟨S, fun i => (hS i).trans hc, simulatable (h.cover hf P O) hs⟩

theorem isPINI [Fintype κ] {G : Gadget ι κ n n V R W} {G' : Gadget ι κ n n V R' W'}
    {e : R ≃ R'} (h : G.Refines G' e) {t : ℕ} (hG : IsPINI G' t) : IsPINI G t := by
  choose f hf using h.wire
  intro P A hP
  have hc : (P.image f).card ≤ P.card := Finset.card_image_le
  obtain ⟨B, hB, hs⟩ := hG (P.image f) A (by omega)
  exact ⟨B, hB.trans hc, simulatable (h.cover hf P (Finset.univ ×ˢ A)) hs⟩

end Gadget.Refines

/-- A `SameDist` statement for input shares that are the images of shares in a type `U`.
The sample space is the set of the sharings in `U` of the secrets `s`, together with the random
values of the gadget. The map `φ : U → V` sends each share to the value type of the gadget. This
map is arbitrary: it does not have to be injective. For each set of at most `t` wires, the
observed values have the same distribution for the secrets `s` and `s'`.

The interpretation as probing security needs sample spaces that are not empty: each secret must
have a sharing, and `R` must not be empty. For an empty sample space, `SameDist` has no content.

For `U = V` and `φ = id`, this is `IsNI.isProbingSecure`. -/
theorem IsNI.sameDist_embedded {U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U]
    [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI U} {t : ℕ} (h : IsNI G t)
    (henc : enc.IsPrivate t) (φ : U → V) (P : Finset W) (hP : P.card ≤ t) (s s' : ι → U) :
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.obs P (fun i j => φ ((p.1 i).1 j)) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.obs P (fun i j => φ ((p.1 i).1 j)) p.2) := by
  obtain ⟨S, hS, hs⟩ := h P hP
  have hs' : Simulatable (fun (x : ι → Fin nI → U) r => G.obs P (fun i j => φ (x i j)) r) S :=
    fun x y hxy => hs _ _ fun i j hj => congrArg φ (hxy i j hj)
  exact (hs'.joint_sharing (fun i => (hS i).trans hP) henc s s').comp Prod.snd

end Masking
