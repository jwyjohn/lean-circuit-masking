/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight
public import Masking.Security.Folklore.Intersection
public import Masking.Security.Composition
public import Masking.Composition.PINI
public import Masking.Gadgets.Linear

/-!
# The relation between PINI and SNI for a gadget with one input and one output

`Masking.IsSNI.isPINI` gives: SNI implies PINI for one input sharing and one output sharing. This file
examines the other direction.

## The candidate condition

`Masking.PINILimits.OutputsFree G t`: each set of at most `t` output shares, without internal probes,
is simulatable from no input share. SNI implies this condition.

* For the order one, the condition is exact: `IsSNI G 1 ↔ IsPINI G 1 ∧ OutputsFree G 1`
  (`Masking.PINILimits.isSNI_one_iff_isPINI_and_outputsFree`).
* For the order two, the condition is not sufficient. The refresh `Masking.refreshMasks` with three
  shares of positive width is PINI for each order, each two of its output shares are simulatable from no input share, and
  it is not 2-SNI (`Masking.PINILimits.refreshMasks_three_isPINI_outputsFree_not_isSNI`).

## A sufficient condition for each order

`Masking.PINILimits.ProbesAvoidOutputs G t`: each observation (internal probes `P`, output indices `A`,
`|P| + |A| ≤ t`) is simulatable from a set of input shares that has no index in `A`. Then PINI gives SNI
(`Masking.PINILimits.isSNI_of_isPINI_of_probesAvoidOutputs`). The proof uses the intersection lemma
`Masking.Simulatable.inter`. The condition is not necessary for SNI for an order of two or more: an SNI
gadget can have an input share as a wire (`Masking.PINILimits.freshOutputs_isSNI`,
`Masking.PINILimits.freshOutputs_not_probesAvoidOutputs`).

## A fixed gadget after a PINI conversion

* A `t`-SNI refresh after a `t`-PINI gadget with one intermediate sharing gives a `t`-SNI gadget
  (`Masking.PINILimits.isSNI_comp_of_isPINI`). This is `Masking.IsSNI.comp_isNI`.
* Such a refresh cannot be cheap in random values. If a gadget after the conversion
  `Masking.PINILimits.evenMaskB2A` gives an `n`-SNI conversion, then the gadget has a multiple of
  `2 ^ n` random values, for one or more bits
  (`Masking.PINILimits.two_pow_dvd_card_of_isSNI_comp_evenMaskB2A`). For `n ≥ 1` this excludes a
  deterministic gadget with a singleton tape.
-/

@[expose] public section

namespace Masking

namespace PINILimits

open Cslib.Circuits

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Each set of at most `t` output shares, without internal probes, is simulatable from no input
share. -/
def OutputsFree (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ O : Finset (κ × Fin nO), O.card ≤ t → Simulatable (G.obs (G.outWires O)) fun _ => ∅

/-- Check the simulation condition for all output sets in the budget. -/
instance OutputsFree.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (OutputsFree G t) := by
  unfold OutputsFree
  infer_instance

/-- Strong non-interference gives the condition. -/
theorem outputsFree_of_isSNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t) :
    OutputsFree G t :=
  fun O hO => Masking.IsSNI.simulatable_outputs h O hO

/-- For the order one, with one input sharing and one output sharing: a gadget is SNI if and only if
it is PINI and each output share is simulatable from no input share. -/
theorem isSNI_one_iff_isPINI_and_outputsFree (G : Gadget (Fin 1) (Fin 1) n n V R W) :
    IsSNI G 1 ↔ IsPINI G 1 ∧ OutputsFree G 1 := by
  refine ⟨fun h => ⟨Masking.IsSNI.isPINI h, outputsFree_of_isSNI h⟩, fun ⟨hp, ho⟩ => ?_⟩
  apply isSNI_one_of_wire
  · intro w
    obtain ⟨S, hS, hs⟩ := ((isPINI_one_iff_wire G).mp hp).1 w
    exact ⟨fun _ => S, fun _ => hS, hs⟩
  · intro l j
    have hs := ho {(l, j)} (by simp)
    have mem : G.out l j ∈ G.outWires {(l, j)} := by simp [Gadget.outWires]
    exact hs.comp fun o => o ⟨G.out l j, mem⟩

/-- For the order two the condition of `Masking.PINILimits.isSNI_one_iff_isPINI_and_outputsFree` is not
sufficient. The refresh with three shares and two random words is 2-PINI, each two of its output
shares are simulatable from no input share, and it is not 2-SNI, for one or more bits. -/
theorem refreshMasks_three_isPINI_outputsFree_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    IsPINI ((refreshMasks 3 k).toGadget (wordInterp k)) 2 ∧
      OutputsFree ((refreshMasks 3 k).toGadget (wordInterp k)) 2 ∧
      ¬ IsSNI ((refreshMasks 3 k).toGadget (wordInterp k)) 2 :=
  ⟨refreshMasks_isPINI 3 k 2, fun O hO => refreshMasks_outputs_simulatable 3 k O hO,
    refreshMasks_three_not_isSNI k hk⟩

/-- Each observation with internal probes `P` and output indices `A`, `|P| + |A| ≤ t`, is simulatable
from a set of input shares that has no index in `A`. -/
def ProbesAvoidOutputs (G : Gadget (Fin 1) (Fin 1) n n V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ S : Finset (Fin n), Disjoint S A ∧ Simulatable (G.obs (P ∪ G.outWiresAt A)) fun _ => S

/-- Check for a disjoint simulator set at every permitted observation. -/
instance ProbesAvoidOutputs.decidable [Fintype V] [Fintype W]
    (G : Gadget (Fin 1) (Fin 1) n n V R W) (t : ℕ) : Decidable (ProbesAvoidOutputs G t) := by
  unfold ProbesAvoidOutputs
  infer_instance

/-- With one input sharing and one output sharing: a PINI gadget whose observations never need an
input share with the index of a requested output share is SNI. -/
theorem isSNI_of_isPINI_of_probesAvoidOutputs {G : Gadget (Fin 1) (Fin 1) n n V R W} {t : ℕ}
    (hp : IsPINI G t) (ha : ProbesAvoidOutputs G t) : IsSNI G t := by
  intro P O hPO
  let A : Finset (Fin n) := O.image Prod.snd
  have hA : G.outWiresAt A = G.outWires O := by
    ext w
    simp only [Gadget.outWiresAt, Gadget.outWires, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨⟨l, j⟩, ⟨⟨l', j'⟩, hO, rfl⟩, rfl⟩
      exact ⟨(l', j'), hO, by rw [Subsingleton.elim l' l]⟩
    · rintro ⟨⟨l, j⟩, hO, rfl⟩
      exact ⟨(l, j), ⟨(l, j), hO, rfl⟩, rfl⟩
  have hc : P.card + A.card ≤ t := by
    have hi := Finset.card_image_le (s := O) (f := Prod.snd)
    change P.card + (O.image Prod.snd).card ≤ t
    omega
  obtain ⟨B, hB, hs₁⟩ := hp P A hc
  obtain ⟨S, hS, hs₂⟩ := ha P A hc
  rw [hA] at hs₁ hs₂
  refine ⟨fun _ => (A ∪ B) ∩ S, fun _ => ?_, hs₁.inter hs₂⟩
  refine (Finset.card_le_card ?_).trans hB
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_inter.mp hj
  rcases Finset.mem_union.mp hj₁ with hjA | hjB
  · exact absurd hjA (Finset.disjoint_left.mp hS hj₂)
  · exact hjB

/-- A gadget whose output shares are fresh random values. Its internal wires are the input shares.
It is not a correct refresh. It shows that an SNI gadget can fail
`Masking.PINILimits.ProbesAvoidOutputs`. -/
def freshOutputs (n : ℕ) (V : Type*) : Gadget (Fin 1) (Fin 1) n n V (Fin n → V) (Fin n ⊕ Fin n) where
  wire
    | .inl j, x, _ => x 0 j
    | .inr j, _, r => r j
  out _ j := .inr j

/-- The gadget `Masking.PINILimits.freshOutputs` is SNI for each order. -/
theorem freshOutputs_isSNI (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ) :
    IsSNI (freshOutputs n V) t := by
  intro P O _
  refine ⟨fun _ => P.toLeft, fun _ => Finset.card_toLeft_le, ?_⟩
  refine simulatable_of_pointwise fun x x' hx r => funext fun w => ?_
  obtain ⟨w, hw⟩ := w
  cases w with
  | inl j =>
    have hj : Sum.inl j ∈ P := by
      rcases Finset.mem_union.mp hw with h | h
      · exact h
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h
        exact absurd hp (by simp [freshOutputs])
    exact hx 0 j (Finset.mem_toLeft.mpr hj)
  | inr j => rfl

/-- The gadget `Masking.PINILimits.freshOutputs` does not have the property
`Masking.PINILimits.ProbesAvoidOutputs` for the order two: the input share 0 and the output share 0
together need the input share 0. -/
theorem freshOutputs_not_probesAvoidOutputs (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    [Nontrivial V] : ¬ ProbesAvoidOutputs (freshOutputs (n + 1) V) 2 := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {.inl 0} {0} (by simp)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have h0 : (0 : Fin (n + 1)) ∉ S := Finset.disjoint_singleton_right.mp hS
  have hsd := hs (fun _ _ => a) (fun _ => Function.update (fun _ => a) 0 b) (by
    intro i j hj
    have hne : j ≠ 0 := by
      rintro rfl
      exact h0 hj
    change a = Function.update (fun _ : Fin (n + 1) => a) 0 b j
    rw [Function.update_of_ne hne])
  have mem : (.inl 0 : Fin (n + 1) ⊕ Fin (n + 1)) ∈
      ({.inl 0} : Finset _) ∪ (freshOutputs (n + 1) V).outWiresAt {0} := by simp
  have hc := hsd.comp fun o => o ⟨.inl 0, mem⟩
  have e : ((fun o : ↥(({.inl 0} : Finset _) ∪ (freshOutputs (n + 1) V).outWiresAt {0}) → V =>
      o ⟨.inl 0, mem⟩) ∘ (freshOutputs (n + 1) V).obs _
        (fun _ => Function.update (fun _ => a) 0 b)) = fun _ => b := by
    funext r
    simp [freshOutputs]
  rw [e] at hc
  have : Nonempty (Fin (n + 1) → V) := ⟨fun _ => a⟩
  exact hab (SameDist.eq_of_const hc)

end

/-! ### A fixed gadget after a PINI conversion -/

section

variable {μ : Type*} {nM : ℕ} {R₁ R₂ W₁ W₂ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq V]
  [DecidableEq W₁] [DecidableEq W₂]

/-- A `t`-SNI gadget (for example a refresh) after a `t`-PINI gadget gives a `t`-SNI gadget. -/
theorem isSNI_comp_of_isPINI [Fintype κ] [Unique κ] {G₂ : Gadget κ μ n nO V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsPINI G₁ t) :
    IsSNI (G₂.comp G₁) t :=
  h₂.comp_isNI h₁.isNI

/-- Let a gadget `G₂` after the conversion `Masking.PINILimits.evenMaskB2A n k` give a correct `n`-SNI
Boolean to arithmetic conversion. Then `G₂` has a multiple of `2 ^ n` random values, for one or more
bits. Thus the step from this PINI conversion to an SNI conversion costs at least one random bit for
each of the `n` masks. -/
theorem two_pow_dvd_card_of_isSNI_comp_evenMaskB2A {k : ℕ} (hk : 1 ≤ k)
    {G₂ : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R₂ W₂}
    (hG : Implements (G₂.comp (evenMaskB2A n k)) (xorEncoding (n + 1) k)
      (addEncoding (n + 1) (BitVec k)) fun s => s)
    (h : IsSNI (G₂.comp (evenMaskB2A n k)) n) : 2 ^ n ∣ Fintype.card R₂ := by
  have hd := MixedPINI.two_pow_dvd_card_of_isSNI_b2a hG h
  rw [Fintype.card_prod, card_evenWords] at hd
  have h2 : (2 ^ k) ^ n = (2 ^ (k - 1)) ^ n * 2 ^ n := by
    rw [← Nat.mul_pow, ← Nat.pow_succ]
    congr 2
    omega
  rw [h2] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (by positivity)) hd

end

end PINILimits

end Masking
