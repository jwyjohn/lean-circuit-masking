/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition
public import Masking.Security.Folklore.Separations

/-!
# The effect of fan-out on non-interference

In a fan-out, one sharing goes to two or more inputs. This file gives the general statements.
The file `Masking.Security.Folklore.FanOutInstances` shows that they are exact.

* Without fan-out, non-interference is closed under composition, also for a gadget with two
  inputs.
* With a fan-out of one sharing to at most `m` inputs, a probe set `P` needs at most `m * |P|`
  shares. Thus a `t`-NI gadget stays `t`-probing secure if the encoding is private against
  `m * t` probes.

## Main definitions

* `Masking.Gadget.dup κ n V`: the gadget that copies one sharing to each output in `κ`.

## Main statements

* `Masking.IsNI.comp_par`: two NI gadgets on different inputs, and then a two-input NI gadget, give
  an NI gadget.
* `Masking.IsNI.exists_simulatable_mapInputs`: the number of shares after a fan-out.
* `Masking.IsNI.mapInputs_isProbingSecure`: probing security after a fan-out.
* `Masking.IsNI.mapInputs_of_injective`: a re-indexing of the inputs without fan-out keeps NI.
* `Masking.isNI_dup`, `Masking.isPINI_dup`: the copy gadget is NI and PINI for each order.
* `Masking.IsProbingSecure.of_comp_dup`: a composition with the copy gadget is a fan-out.

## References

* S. Belaïd, *Security of Cryptosystems Against Power-Analysis Attacks*, PhD thesis, 2015,
  Section 4.2.3. The thesis examines the circuit `G(x, x)` for a gadget `G` with two inputs. It gives
  the bound of two shares of `x` for each observation.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020, Proposition 1 and Figure 3.
-/

@[expose] public section

namespace Masking

variable {ι ι' κ μ : Type*} {n nI nM nO : ℕ} {V R W : Type*}

/-! ### Composition without fan-out -/

private theorem out_mem_outWiresAt [Fintype κ] [DecidableEq W] (G : Gadget ι κ nI nM V R W)
    (A : Finset (Fin nM)) (k : κ) (j : Fin nM) (hj : j ∈ A) : G.out k j ∈ G.outWiresAt A :=
  Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_univ k, hj⟩, rfl⟩

/-- **Without fan-out, non-interference is closed under composition.** The gadget `G` has two
inputs. The gadgets `G₁` and `G₂` give these inputs. They have different input sharings and
independent randomness. If the three gadgets are `t`-NI, the composition is `t`-NI. -/
theorem IsNI.comp_par {ι₁ ι₂ κ₁ κ₂ R₁ R₂ R₃ W₁ W₂ W₃ : Type*} [Unique κ₁] [Unique κ₂]
    [Fintype R₁] [Fintype R₂] [Fintype R₃] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    [DecidableEq W₃] {G : Gadget (κ₁ ⊕ κ₂) μ nM nO V R₃ W₃} {G₁ : Gadget ι₁ κ₁ nI nM V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ nI nM V R₂ W₂} {t : ℕ} (h : IsNI G t) (h₁ : IsNI G₁ t) (h₂ : IsNI G₂ t) :
    IsNI (G.comp (G₁.par G₂)) t := by
  intro P hP
  obtain ⟨T, hT, hs⟩ := h P.toRight (Finset.card_toRight_le.trans hP)
  let Q₁ := P.toLeft.toLeft ∪ G₁.outWiresAt (T (.inl default))
  let Q₂ := P.toLeft.toRight ∪ G₂.outWiresAt (T (.inr default))
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  have hd := Finset.card_toLeft_add_card_toRight (u := P.toLeft)
  have hQ₁ : Q₁.card ≤ P.card := by
    have := Finset.card_union_le P.toLeft.toLeft (G₁.outWiresAt (T (.inl default)))
    have := (G₁.card_outWiresAt_le (T (.inl default))).trans (by simpa using hT (.inl default))
    change (P.toLeft.toLeft ∪ G₁.outWiresAt (T (.inl default))).card ≤ _
    omega
  have hQ₂ : Q₂.card ≤ P.card := by
    have := Finset.card_union_le P.toLeft.toRight (G₂.outWiresAt (T (.inr default)))
    have := (G₂.card_outWiresAt_le (T (.inr default))).trans (by simpa using hT (.inr default))
    change (P.toLeft.toRight ∪ G₂.outWiresAt (T (.inr default))).card ≤ _
    omega
  obtain ⟨S₁, hS₁, hs₁⟩ := h₁ Q₁ (hQ₁.trans hP)
  obtain ⟨S₂, hS₂, hs₂⟩ := h₂ Q₂ (hQ₂.trans hP)
  have hpar : Simulatable ((G₁.par G₂).obs (Q₁.disjSum Q₂)) (Sum.elim S₁ S₂) := by
    rw [← Finset.union_empty (Q₁.disjSum Q₂)]
    exact hs₁.par_obs hs₂ (by simp) (by rw [Finset.toRight_disjSum])
      (Finset.empty_subset _)
  refine ⟨Sum.elim S₁ S₂, ?_, ?_⟩
  · rintro (i | i)
    · exact (hS₁ i).trans hQ₁
    · exact (hS₂ i).trans hQ₂
  · rw [← Finset.union_empty P]
    refine hpar.comp_obs hs ?_ (Finset.subset_disjSum.mpr
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩)
      (Finset.Subset.refl _) (Finset.empty_subset _)
    rintro (k | k) j hj
    · rw [Subsingleton.elim k default] at hj ⊢
      exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem_outWiresAt _ _ _ _ hj))
    · rw [Subsingleton.elim k default] at hj ⊢
      exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_union_right _ (out_mem_outWiresAt _ _ _ _ hj))

/-! ### Fan-out -/

section FanOut

variable [Fintype ι] [DecidableEq ι'] [Fintype R] [DecidableEq V]

/-- After a fan-out, the simulator needs the union of the shares for all inputs that get the same
sharing. -/
theorem Simulatable.mapInputs {G : Gadget ι κ nI nO V R W} {P : Finset W}
    {S : ι → Finset (Fin nI)} (h : Simulatable (G.obs P) S) (f : ι → ι') :
    Simulatable ((G.mapInputs f).obs P)
      fun i' => (Finset.univ.filter fun i => f i = i').biUnion S :=
  fun x x' hx => h (fun i => x (f i)) (fun i => x' (f i)) fun i j hj =>
    hx (f i) j (Finset.mem_biUnion.mpr ⟨i, by simp, hj⟩)

/-- **The cost of a fan-out.** If each sharing goes to at most `m` inputs of a `t`-NI gadget, each
set `P` of at most `t` probes is simulatable from at most `m * |P|` shares of each sharing. -/
theorem IsNI.exists_simulatable_mapInputs {G : Gadget ι κ nI nO V R W} {t m : ℕ} (h : IsNI G t)
    {f : ι → ι'} (hf : ∀ i', (Finset.univ.filter fun i => f i = i').card ≤ m) (P : Finset W)
    (hP : P.card ≤ t) :
    ∃ S : ι' → Finset (Fin nI), (∀ i', (S i').card ≤ m * P.card) ∧
      Simulatable ((G.mapInputs f).obs P) S := by
  obtain ⟨S, hS, hs⟩ := h P hP
  exact ⟨_, fun i' => (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hS i).trans
    (Nat.mul_le_mul_right _ (hf i')), hs.mapInputs f⟩

/-- **Probing security after a fan-out.** If each sharing goes to at most `m` inputs of a `t`-NI
gadget, the result is `t`-probing secure for each encoding that is private against `m * t`
probes. -/
theorem IsNI.mapInputs_isProbingSecure [Fintype ι'] [DecidableEq W] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t m : ℕ} (h : IsNI G t) {f : ι → ι'}
    (hf : ∀ i', (Finset.univ.filter fun i => f i = i').card ≤ m) (henc : enc.IsPrivate (m * t)) :
    IsProbingSecure (G.mapInputs f) enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h.exists_simulatable_mapInputs hf P hP
  exact (hs.joint_sharing (fun i' => (hS i').trans (Nat.mul_le_mul_left m hP)) henc s s').comp
    Prod.snd

/-- A re-indexing of the inputs without fan-out keeps non-interference. -/
theorem IsNI.mapInputs_of_injective {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t)
    {f : ι → ι'} (hf : Function.Injective f) : IsNI (G.mapInputs f) t := by
  intro P hP
  have hf' (i' : ι') : (Finset.univ.filter fun i => f i = i').card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => hf ?_
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  simpa only [Nat.one_mul] using h.exists_simulatable_mapInputs hf' P hP

end FanOut

/-! ### The copy gadget -/

/-- The gadget that copies one sharing to each output in `κ`. It has only its input wires. -/
def Gadget.dup (κ : Type*) (n : ℕ) (V : Type*) : Gadget Unit κ n n V Unit (Unit × Fin n) :=
  (Gadget.wiring Unit n V).comapOutputs fun _ => ()

/-- The copy gadget is non-interfering for each order. -/
theorem isNI_dup [DecidableEq V] (t : ℕ) : IsNI (Gadget.dup κ n V) t :=
  fun P hP => isNI_wiring (ι := Unit) (n := n) (V := V) t P hP

/-- The copy gadget is probe-isolating non-interfering for each order. -/
theorem isPINI_dup [DecidableEq V] [Fintype κ] (t : ℕ) : IsPINI (Gadget.dup κ n V) t :=
  (isPINI_wiring t).comapOutputs _

/-- A composition with the copy gadget is a fan-out: if the composition is probing secure, the
gadget with the same sharing on each input is probing secure. -/
theorem IsProbingSecure.of_comp_dup [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]
    {G : Gadget κ μ n nO V R W} {enc : Encoding n V} {t : ℕ}
    (h : IsProbingSecure (G.comp (Gadget.dup κ n V)) enc t) :
    IsProbingSecure (G.mapInputs fun _ => ()) enc t := by
  intro P hP s s'
  -- Read the observation on the second gadget, and remove the randomness of the copy gadget.
  have hc := (h (P.map .inr) (by simpa using hP) s s').comp
    fun v (w : P) => v ⟨.inr w.1, Finset.mem_map_of_mem _ w.2⟩
  let e (a : Unit → V) : ((i : Unit) → enc.Sharing (a i)) × R ≃
      ((i : Unit) → enc.Sharing (a i)) × Unit × R :=
    (Equiv.refl _).prodCongr (Equiv.punitProd R).symm
  have he (a : Unit → V) (v : P → V) := count_comp_equiv (e a)
    (fun p => (G.comp (Gadget.dup κ n V)).obs (P.map .inr) (fun i => (p.1 i).1) p.2 |>
      fun v (w : P) => v ⟨.inr w.1, Finset.mem_map_of_mem _ w.2⟩) v
  intro v
  have hv := hc v
  rw [← Fintype.card_congr (e s), ← Fintype.card_congr (e s')] at hv
  exact (congrArg (· * _) (he s v)).trans (hv.trans (congrArg (· * _) (he s' v)).symm)

end Masking
