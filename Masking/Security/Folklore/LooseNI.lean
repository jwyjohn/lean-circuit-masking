/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Security.Folklore.Intersection

/-!
# The loose form and the tight form of non-interference

The literature has two forms of `t`-non-interference. Both forms examine each set `P` of at most
`t` probes.

* The tight form permits at most `|P|` shares of each input. This is `Masking.IsNI`.
* The loose form permits at most `t` shares of each input. This is `Masking.IsLooseNI`.

The tight form gives the loose form. The loose form gives the tight form under two conditions:

* `t < nI`: the order is less than the number of input shares;
* `Masking.Gadget.InputsProbeable`: each input share is a wire that the adversary can probe.

This file proves the equivalence, and it gives a counterexample for each of the two conditions.

## Main definitions

* `Masking.IsLooseNI G t`: the loose form.
* `Masking.Gadget.InputsProbeable G`: each input share is a wire of the gadget.
* `Masking.Gadget.withInputs G`: the gadget `G` with one more wire for each input share.
* `Masking.partialXor J k`: a gadget with one wire, which is the XOR of the shares in `J`.

## Main statements

* `Masking.IsNI.isLooseNI`: the tight form gives the loose form.
* `Masking.IsLooseNI.isNI`: the loose form gives the tight form under the two conditions.
* `Masking.isNI_iff_forall_isLooseNI`: without conditions, the tight form for `t` is the loose form
  for each order that is at most `t`.
* `Masking.MaskedCircuit.isLooseNI_iff_isNI`: the equivalence for circuits.
* `Masking.isLooseNI_partialXor_iff`, `Masking.isNI_partialXor_iff`: the exact orders of the
  counterexample.
* `Masking.partialXor_three`: the counterexample with three shares, the order two, and one wire
  `x 0 ⊕ x 1`.
* `Masking.IsLooseNI.isProbingSecure`: the loose form is sufficient for probing security.

## Implementation notes

The equivalence uses the least simulation set. Thus it needs a finite number of inputs.

## References

* S. Belaïd, *Security of Cryptosystems Against Power-Analysis Attacks*, PhD thesis, 2015.
  Definition 12 is the loose form (`t`-NI). Definition 13 is the tight form (`t`-TNI). The thesis
  always includes the input wires in the leakage of a gadget. This is `Gadget.InputsProbeable`.

The proofs in this file are derivations of this project.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {n nI nM nO : ℕ} {V R W : Type*}

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- `t`-non-interference in the loose form: each set of at most `t` wires is simulatable from at
most `t` shares of each input. The tight form `IsNI` has the bound `|P|` for the probe set `P`. -/
def IsLooseNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S

instance IsLooseNI.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (IsLooseNI G t) := by
  unfold IsLooseNI
  infer_instance

omit [DecidableEq W] in
/-- The tight form gives the loose form. -/
theorem IsNI.isLooseNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t) : IsLooseNI G t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h P hP
  exact ⟨S, fun i => (hS i).trans hP, hs⟩

omit [DecidableEq W] in
/-- The tight form for the order `t` is the loose form for each order that is at most `t`.
This equivalence has no conditions. -/
theorem isNI_iff_forall_isLooseNI {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsNI G t ↔ ∀ t' ≤ t, IsLooseNI G t' :=
  ⟨fun h _ ht => (h.mono ht).isLooseNI, fun h P hP => h P.card hP P le_rfl⟩

omit [DecidableEq W] in
/-- If the order is not less than the number of input shares, each gadget is loosely
non-interfering. Thus the condition `t < nI` of `IsLooseNI.isNI` is necessary. -/
theorem isLooseNI_of_le (G : Gadget ι κ nI nO V R W) {t : ℕ} (ht : nI ≤ t) : IsLooseNI G t :=
  fun _ _ => ⟨fun _ => Finset.univ, fun _ => by simpa using ht, simulatable_univ _⟩

omit [DecidableEq W] in
/-- Loose non-interference is a bound on the least simulation set. -/
theorem isLooseNI_iff_card_simSupport [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsLooseNI G t ↔ ∀ P : Finset W, P.card ≤ t → ∀ i, (simSupport (G.obs P) i).card ≤ t := by
  refine ⟨fun h P hP i => ?_, fun h P hP => ⟨_, h P hP, simulatable_simSupport _⟩⟩
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (Finset.card_le_card (hs.simSupport_subset i)).trans (hS i)

/-- The loose form is sufficient for probing security with a private encoding. -/
theorem IsLooseNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsLooseNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (hs.joint_sharing hS henc s s').comp Prod.snd

end

/-! ### Gadgets with input shares that are wires -/

namespace Gadget

/-- Each input share is a wire of the gadget. Thus the adversary can probe it. -/
def InputsProbeable (G : Gadget ι κ nI nO V R W) : Prop :=
  ∀ (i : ι) (j : Fin nI), ∃ w, ∀ x r, G.wire w x r = x i j

instance InputsProbeable.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype W] (G : Gadget ι κ nI nO V R W) : Decidable G.InputsProbeable := by
  unfold InputsProbeable
  infer_instance

/-- The gadget `G` with one more wire for each input share. -/
def withInputs (G : Gadget ι κ nI nO V R W) : Gadget ι κ nI nO V R (W ⊕ ι × Fin nI) where
  wire
    | .inl w, x, r => G.wire w x r
    | .inr p, x, _ => x p.1 p.2
  out k j := .inl (G.out k j)

theorem inputsProbeable_withInputs (G : Gadget ι κ nI nO V R W) :
    G.withInputs.InputsProbeable :=
  fun i j => ⟨.inr (i, j), fun _ _ => rfl⟩

@[simp]
theorem output_withInputs (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (r : R) :
    G.withInputs.output x r = G.output x r := rfl

theorem inputsProbeable_wiring (ι : Type*) (n : ℕ) (V : Type*) :
    (wiring ι n V).InputsProbeable :=
  fun i j => ⟨(i, j), fun _ _ => rfl⟩

/-- In a sequential composition, the first gadget gives the wires of the input shares. -/
theorem InputsProbeable.comp {R₁ R₂ W₁ W₂ : Type*} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    (h : G₁.InputsProbeable) (G₂ : Gadget κ μ nM nO V R₂ W₂) : (G₂.comp G₁).InputsProbeable := by
  intro i j
  obtain ⟨w, hw⟩ := h i j
  exact ⟨.inl w, fun x r => hw x r.1⟩

/-- Fan-out keeps the wires of the input shares, if each new input goes to an old input. -/
theorem InputsProbeable.mapInputs {ι' : Type*} {G : Gadget ι κ nI nO V R W}
    (h : G.InputsProbeable) {f : ι → ι'} (hf : Function.Surjective f) :
    (G.mapInputs f).InputsProbeable := by
  intro i' j
  obtain ⟨i, rfl⟩ := hf i'
  obtain ⟨w, hw⟩ := h i j
  exact ⟨w, fun x r => hw (fun l => x (f l)) r⟩

end Gadget

/-- In a masked circuit that has each share as a circuit input, the input shares are wires. -/
theorem MaskedCircuit.Complete.inputsProbeable {σ : Cslib.Circuits.Signature.{0}} [Inhabited V]
    {c : MaskedCircuit σ ι κ nI nO} (h : c.Complete) (I : Cslib.Circuits.Interpretation σ V) :
    (c.toGadget I).InputsProbeable := by
  intro i j
  obtain ⟨a, ha⟩ := h (.inl (i, j))
  exact ⟨some (.input a), fun x r => c.toGadget_wire_input_share I x r a (i, j) ha⟩

/-! ### The equivalence -/

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- **The loose form gives the tight form.** The conditions are: the order `t` is less than the
number of input shares, and each input share is a wire.

The proof adds probes on input shares that are not in the least simulation set of `P`, until the
probe set has `t` elements. If `P` needs more than `|P|` shares, the new probe set needs more than
`t` shares. -/
theorem IsLooseNI.isNI [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsLooseNI G t)
    (ht : t < nI) (hG : G.InputsProbeable) : IsNI G t := by
  rw [isNI_iff_card_simSupport]
  intro P hP i
  by_contra hlt
  let S := simSupport (G.obs P) i
  have hlt : P.card < S.card := Nat.lt_of_not_le hlt
  -- The new probes: input shares that are not in `S`.
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (Nat.min_le_right (t - P.card) (Finset.univ \ S).card)
  have hcompl : (Finset.univ \ S).card = nI - S.card := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have hdisj : Disjoint S T :=
    Finset.disjoint_of_subset_right hT (Finset.disjoint_sdiff)
  have hbig : t < (S ∪ T).card := by
    have : S.card ≤ nI := by simpa using Finset.card_le_univ S
    rw [Finset.card_union_of_disjoint hdisj, hTc, hcompl]
    omega
  choose w hw using hG i
  have hQ : (P ∪ T.image w).card ≤ t := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := T) (f := w)
    omega
  obtain ⟨S', hS', hs⟩ := h _ hQ
  refine Nat.lt_irrefl t (hbig.trans_le ((Finset.card_le_card ?_).trans (hS' i)))
  refine Finset.union_subset
    ((hs.restrict_obs Finset.subset_union_left).simSupport_subset i) fun j hj => ?_
  -- The set `S` is not empty. Thus the observation is not constant, and `V` and `R` are not trivial.
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  obtain ⟨x, x', _, hne⟩ := mem_simSupport.mp hj₀
  have : Nonempty R := by
    by_contra hR
    have := not_nonempty_iff.mp hR
    exact hne fun v => by simp [count]
  have : Nontrivial V := by
    by_contra hV
    have := not_nontrivial_iff_subsingleton.mp hV
    exact hne (by rw [Subsingleton.elim x x'])
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  by_contra hjS
  classical
  let y : ι → Fin nI → V := fun i' j' => if i' = i ∧ j' = j then b else a
  have hy : AgreeOn S' (fun _ _ => a) y := by
    intro i' j' hj'
    refine (ite_eq_right ?_).symm
    rintro ⟨rfl, rfl⟩
    exact hjS hj'
  obtain ⟨e, he⟩ := (hs _ _ hy).exists_equiv
  have hm : w j ∈ P ∪ T.image w := Finset.mem_union_right _ (Finset.mem_image_of_mem w hj)
  have hv := congrFun (he (Classical.arbitrary R)) ⟨w j, hm⟩
  simp only [Gadget.obs_apply, hw] at hv
  exact hab (hv.symm.trans (ite_eq_left ⟨rfl, rfl⟩))

/-- The two forms of non-interference are equivalent under the two conditions. -/
theorem isLooseNI_iff_isNI [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} (ht : t < nI)
    (hG : G.InputsProbeable) : IsLooseNI G t ↔ IsNI G t :=
  ⟨fun h => h.isNI ht hG, IsNI.isLooseNI⟩

end

/-- For a masked circuit that has each share as a circuit input, the two forms are equivalent for
each order that is less than the number of input shares. Each circuit of
`MaskedCircuit.build` obeys the condition `Complete`. -/
theorem MaskedCircuit.isLooseNI_iff_isNI {σ : Cslib.Circuits.Signature.{0}} [Finite ι]
    [Inhabited V] [Fintype V] [DecidableEq V] {c : MaskedCircuit σ ι κ nI nO} (h : c.Complete)
    (I : Cslib.Circuits.Interpretation σ V) {t : ℕ} (ht : t < nI) :
    IsLooseNI (c.toGadget I) t ↔ IsNI (c.toGadget I) t :=
  Masking.isLooseNI_iff_isNI ht (h.inputsProbeable I)

/-! ### The counterexamples -/

/-- A gadget with one input sharing and one wire. The wire is the XOR of the shares in `J`.
The input shares are not wires of this gadget. -/
def partialXor (J : Finset (Fin n)) (k : ℕ) :
    Gadget Unit Unit n 1 (BitVec k) Unit Unit where
  wire _ x _ := xorSum fun j => if j ∈ J then x () j else 0
  out _ _ := ()

/-- The least simulation set of the wire of `partialXor J k` is `J`. -/
theorem simulatable_partialXor_iff {J : Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k) {P : Finset Unit}
    (hP : P.Nonempty) {S : Unit → Finset (Fin n)} :
    Simulatable ((partialXor J k).obs P) S ↔ J ⊆ S () := by
  constructor
  · intro h j hj
    by_contra hjS
    let y : Unit → Fin n → BitVec k := fun _ => Function.update (fun _ => 0) j 1
    have hy : AgreeOn S (fun _ _ => 0) y := by
      intro _ l hl
      have hne : l ≠ j := fun e => hjS (e ▸ hl)
      simp [y, hne]
    obtain ⟨e, he⟩ := (h _ _ hy).exists_equiv
    obtain ⟨w, hw⟩ := hP
    have hv := congrFun (he ()) ⟨w, hw⟩
    have h₁ : xorSum (fun l => if l ∈ J then y () l else 0) = 1 := by
      rw [show (fun l => if l ∈ J then y () l else 0) = Function.update (fun _ => 0) j 1 from ?_]
      · exact xorSum_update_zero j 1
      · funext l
        by_cases hl : l = j
        · subst hl
          simp [hj, y]
        · simp [y, hl]
    have h₀ : xorSum (fun l => if l ∈ J then (0 : BitVec k) else 0) = 0 := by
      simp only [ite_self]
      exact xorSum_const_zero
    exact one_ne_zero_bitVec hk (h₁.symm.trans (hv.trans h₀))
  · intro h
    refine simulatable_of_pointwise fun x x' hx _ => funext fun _ => ?_
    refine congrArg xorSum (funext fun l => ?_)
    by_cases hl : l ∈ J
    · simp [hl, hx () l (h hl)]
    · simp [hl]

/-- The gadget `partialXor J k` is loosely `t`-non-interfering exactly for `|J| ≤ t`. -/
theorem isLooseNI_partialXor_iff {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsLooseNI (partialXor J k) t ↔ J.card ≤ t := by
  constructor
  · intro h
    obtain ⟨S, hS, hs⟩ := h {()} (by simpa using ht)
    exact (Finset.card_le_card
      ((simulatable_partialXor_iff hk (by simp)).mp hs)).trans (hS ())
  · intro h P _
    refine ⟨fun _ => J, fun _ => h, ?_⟩
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact simulatable_of_pointwise fun _ _ _ _ => funext fun w =>
        absurd w.2 (Finset.notMem_empty _)
    · exact (simulatable_partialXor_iff hk hP).mpr (Finset.Subset.refl _)

/-- The gadget `partialXor J k` is `t`-non-interfering in the tight form only if `J` has at most
one share. -/
theorem isNI_partialXor_iff {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsNI (partialXor J k) t ↔ J.card ≤ 1 := by
  constructor
  · intro h
    exact (isLooseNI_partialXor_iff hk le_rfl).mp (h.mono ht).isLooseNI
  · intro h
    rw [isNI_iff_forall_isLooseNI]
    intro t' _
    rcases Nat.eq_zero_or_pos t' with rfl | ht'
    · exact (isNI_zero _).isLooseNI
    · exact (isLooseNI_partialXor_iff hk ht').mpr (h.trans ht')

/-- **The condition on the input shares is necessary.** For each order `t ≥ 2` and each number of
shares `n > t`, a gadget exists that is `t`-non-interfering in the loose form and not in the tight
form. Its input shares are not wires. -/
theorem exists_isLooseNI_not_isNI (n t k : ℕ) (ht : 2 ≤ t) (htn : t < n) (hk : 1 ≤ k) :
    ∃ J : Finset (Fin n), IsLooseNI (partialXor J k) t ∧ ¬ IsNI (partialXor J k) t := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset (Fin n)).card by simpa using htn.le)
  exact ⟨J, (isLooseNI_partialXor_iff hk (by omega)).mpr hJ.le,
    fun h => by have := (isNI_partialXor_iff hk (by omega)).mp h; omega⟩

/-- The counterexample with three shares, the order two, and one wire `x 0 ⊕ x 1`. It is loosely
2-non-interfering. It is not 2-non-interfering in the tight form. It is also not loosely
1-non-interfering. Thus the loose form is not monotone in the order. -/
theorem partialXor_three (k : ℕ) (hk : 1 ≤ k) :
    (∀ x r, (partialXor ({0, 1} : Finset (Fin 3)) k).wire () x r = x () 0 ^^^ x () 1) ∧
      IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) k) 2 ∧
      ¬ IsNI (partialXor ({0, 1} : Finset (Fin 3)) k) 2 ∧
      ¬ IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) k) 1 := by
  refine ⟨fun x _ => ?_, (isLooseNI_partialXor_iff hk (by omega)).mpr (by decide),
    fun h => absurd ((isNI_partialXor_iff hk (by omega)).mp h) (by decide),
    fun h => absurd ((isLooseNI_partialXor_iff hk le_rfl).mp h) (by decide)⟩
  change xorSum _ = _
  simp [xorSum_succ]

/-- With one more wire for each input share, the gadget is not loosely `t`-non-interfering for
`2 ≤ |J|` and `1 ≤ t < n`. Thus the counterexample disappears when the input shares are wires. -/
theorem not_isLooseNI_withInputs_partialXor {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k)
    (hJ : 2 ≤ J.card) (ht : 1 ≤ t) (htn : t < n) :
    ¬ IsLooseNI (partialXor J k).withInputs t := by
  intro h
  have hNI := h.isNI htn (partialXor J k).inputsProbeable_withInputs
  obtain ⟨S, hS, hs⟩ := hNI {.inl ()} (by simpa using ht)
  have hs' : Simulatable ((partialXor J k).obs {()}) S :=
    hs.comp fun v w => v ⟨.inl w.1, by simp⟩
  have := Finset.card_le_card ((simulatable_partialXor_iff hk (by simp)).mp hs')
  have := hS ()
  simp at this
  omega

/-- **The condition `t < nI` is necessary.** For each order `t` that is not less than the number of
shares `n ≥ 2`, the gadget with the wire `x 0 ⊕ … ⊕ x (n - 1)` and with a wire for each input
share is `t`-non-interfering in the loose form and not in the tight form. -/
theorem isLooseNI_not_isNI_of_le (n t k : ℕ) (hn : 2 ≤ n) (htn : n ≤ t) (hk : 1 ≤ k) :
    (partialXor (Finset.univ : Finset (Fin n)) k).withInputs.InputsProbeable ∧
      IsLooseNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t ∧
      ¬ IsNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t :=
  ⟨Gadget.inputsProbeable_withInputs _, isLooseNI_of_le _ htn, fun h =>
    not_isLooseNI_withInputs_partialXor hk (by simpa using hn) le_rfl (by omega)
      (h.mono (by omega)).isLooseNI⟩

end Masking
