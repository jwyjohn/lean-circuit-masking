/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Transfer
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Share-wise functions of independent SNI gadgets

The conversion of `k` bits applies one SNI gadget to each input sharing, with independent random
values. Then it computes share-wise functions: a value of share `j` is a function of the output
shares `j` of the `k` gadgets. This file proves that such a composition is SNI.

## Main definitions

* `Masking.IsTotalSNI G t`: strong non-interference with a bound on the total number of input
  shares. The simulation of `|P|` internal probes uses at most `|P|` input shares, counted over
  all inputs together. In `Masking.IsSNI`, the bound holds for each input separately.
* `Masking.Gadget.shareWise G f c₀`: one copy of `G` for each input, and the wires `f c` for each
  share index. The output is the wire `c₀`.

## Main statements

* `Masking.IsTotalSNI.isSNI`: the total bound gives the bound for each input.
* `Masking.IsSNI.shareWise`: if `G` is `t`-SNI, then `G.shareWise f c₀` has the property
  `IsTotalSNI` for the order `t`.
* `Masking.Gadget.Refines.isTotalSNI`: the notion moves along a refinement.

## The proof

A probe on a share-wise wire with index `j` needs the output shares `j` of all copies. This is one
output share of each copy. Thus the probes on the share-wise wires and the output probes are
output probes of each copy. They do not count for the number of input shares.
An internal probe is in one copy only. Thus the numbers of input shares of all copies have a sum
that is at most the number of internal probes.
-/

@[expose] public section

namespace Masking

/-! ### The notion with a total bound -/

section Total

variable {ι κ : Type*} {nI nO : ℕ} {V R R' W W' : Type*}

/-- `t`-strong non-interference with a bound on the total number of input shares.
For a gadget with one input, this is `IsSNI`. -/
def IsTotalSNI [Fintype ι] [Fintype R] [DecidableEq V] [DecidableEq W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∑ i, (S i).card) ≤ P.card ∧ Simulatable (G.obs (P ∪ G.outWires O)) S

variable [Fintype ι] [Fintype R] [Fintype R'] [DecidableEq V] [DecidableEq W] [DecidableEq W']

theorem IsTotalSNI.isSNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsTotalSNI G t) :
    IsSNI G t := by
  intro P O hP
  obtain ⟨S, hS, hs⟩ := h P O hP
  exact ⟨S, fun i => (Finset.single_le_sum (f := fun i => (S i).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans hS, hs⟩

theorem Gadget.Refines.isTotalSNI {G : Gadget ι κ nI nO V R W} {G' : Gadget ι κ nI nO V R' W'}
    {e : R ≃ R'} (h : G.Refines G' e) {t : ℕ} (hG : IsTotalSNI G' t) : IsTotalSNI G t := by
  intro P O hP
  obtain ⟨P', hc, hP'⟩ := h.exists_probes P O
  obtain ⟨S, hS, hs⟩ := hG P' O ((Nat.add_le_add_right hc _).trans hP)
  exact ⟨S, hS.trans hc, Gadget.Refines.simulatable hP' hs⟩

end Total

/-! ### The composition -/

section ShareWise

variable {ι C : Type*} {nI nO : ℕ} {V R W : Type*}

/-- One copy of the gadget `G` for each input, with independent random values, and then share-wise
functions of the output shares. The wire `(c, j)` has the value of `f c` on the output shares `j`
of all copies. The output is the wire `c₀`. -/
def Gadget.shareWise (G : Gadget (Fin 1) (Fin 1) nI nO V R W) (f : C → (ι → V) → V) (c₀ : C) :
    Gadget ι (Fin 1) nI nO V (ι → R) ((ι × W) ⊕ (C × Fin nO)) where
  wire
    | .inl (u, w), x, r => G.wire w (fun _ => x u) (r u)
    | .inr (c, j), x, r => f c fun u => G.output (fun _ => x u) (r u) 0 j
  out _ j := .inr (c₀, j)

variable [Fintype ι] [DecidableEq ι] [DecidableEq C] [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Share-wise functions of the outputs of independent `t`-SNI gadgets give a `t`-SNI gadget.
The bound on the input shares holds for all inputs together. -/
theorem IsSNI.shareWise {G : Gadget (Fin 1) (Fin 1) nI nO V R W} {t : ℕ} (hG : IsSNI G t)
    (f : C → (ι → V) → V) (c₀ : C) : IsTotalSNI (G.shareWise f c₀) t := by
  intro P O hP
  -- The probes on the copy `u`, and the share indices of all other probes.
  let A (u : ι) : Finset (ι × W) := P.toLeft.filter fun p => p.1 = u
  let Q (u : ι) : Finset W := (A u).image Prod.snd
  let J : Finset (Fin nO) := P.toRight.image Prod.snd ∪ O.image Prod.snd
  have hA : ∑ u, (A u).card = P.toLeft.card :=
    (Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_univ p.1).symm
  have hQ (u : ι) : (Q u).card ≤ (A u).card := Finset.card_image_le
  have hQ' (u : ι) : (Q u).card ≤ P.toLeft.card :=
    (hQ u).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hJ : J.card ≤ P.toRight.card + O.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hc : P.toLeft.card + P.toRight.card = P.card := Finset.card_toLeft_add_card_toRight
  have hO : ((Finset.univ : Finset (Fin 1)) ×ˢ J).card = J.card := by simp
  choose S hS hs using fun u => hG (Q u) (Finset.univ ×ˢ J) (by have := hQ' u; omega)
  refine ⟨fun u => S u 0, ?_, ?_⟩
  · calc ∑ u, (S u 0).card ≤ ∑ u, (A u).card :=
          Finset.sum_le_sum fun u _ => (hS u 0).trans (hQ u)
      _ = P.toLeft.card := hA
      _ ≤ P.card := by omega
  · intro x y hxy
    have he (u : ι) := (hs u (fun _ => x u) (fun _ => y u) fun i j hj => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hxy u j hj).exists_equiv
    choose e he using he
    have hout (r : ι → R) {j : Fin nO} (hj : j ∈ J) (u : ι) :
        G.output (fun _ => y u) (e u (r u)) 0 j = G.output (fun _ => x u) (r u) 0 j :=
      congrFun (he u (r u)) ⟨G.out 0 j, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(0, j), by simpa using hj, rfl⟩)⟩
    refine sameDist_of_equiv (Equiv.piCongrRight e) fun r => ?_
    funext ⟨w, hw⟩
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases w with ⟨u, w⟩ | ⟨c, j⟩
      · exact congrFun (he u (r u)) ⟨w, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_toLeft.mpr hw, rfl⟩, rfl⟩)⟩
      · exact congrArg (f c) (funext (hout r (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(c, j), Finset.mem_toRight.mpr hw, rfl⟩))))
    · obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
      exact congrArg (f c₀) (funext (hout r (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k, j), hj, rfl⟩))))

end ShareWise

end Masking
