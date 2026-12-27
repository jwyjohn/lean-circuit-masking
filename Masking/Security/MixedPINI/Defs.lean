/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# PINI for gadgets with different numbers of input shares and output shares

`Masking.IsPINI` compares a set of output share indices with a set of input share indices.
Thus it needs the same number of shares on the two sides.
This file gives a notion for `Gadget ι κ nI nO V R W` with arbitrary `nI` and `nO`.

## The definition

A type `D` of **share domains** connects the two sides.
The label `dI i` is the domain of the input share `i`. The label `dO j` is the domain of the
output share `j`. The notion `Masking.IsPINIOn G dI dO t` is the definition of PINI with domains
in the place of share indices: for a set `P` of probes and a set `A` of domains with
`|P| + |A| ≤ t`, there is a set `B` of at most `|P|` domains, such that the probes and all output
shares in the domains `A` are simulatable from the input shares in the domains `A ∪ B`.

## Design choices

* **Labels, not a relation.** A relation between input indices and output indices is a possible
  alternative. If one output index has two related input indices, then the number of indices can
  increase at each composition step, and the usual proof of the composition theorem does not
  apply. (This is a design argument. The library has no theorem about it.)
  With labels, the middle sharing of a composition has one label function, and the composition
  theorem has no side condition (`Masking.IsPINIOn.comp`).
  If each output share has its own domain, the two forms are equivalent
  (`Masking.isPINIOn_iff_relation`).
* **The cost of a domain is one**, also if the domain has two or more shares. Thus a probe in a
  gadget that folds two shares into one share stays in one domain. The price is the condition in
  the relation to NI (`Masking.IsPINIOn.isNI`): the input labels must be injective. Without this
  condition, the bound is the number of shares in the domains
  (`Masking.IsPINIOn.exists_simulatable_card_le`).
* **A domain can have shares on one side only.** An extreme case has no common domain. Then the
  notion is SNI (`Masking.isSNI_iff_isPINIOn_disjoint`). Thus the labels interpolate between SNI
  (no common domain) and PINI (the same domains).

The group of the shares does not occur in the definition. Thus the notion applies to conversions
between Boolean masking and arithmetic masking.

## Main statements

* `Masking.isPINIOn_id_iff`: for `nI = nO` and the identity labels, the notion is `IsPINI`.
* `Masking.IsPINIOn.isNI`, `Masking.IsPINIOn.isProbingSecure`: the relation to NI and to probing
  security.
* `Masking.IsPINIOn.relabel`: a change of the labels.
* `Masking.IsPINIOn.of_card_le`: if there are at most `t + 1` domains, then the order `t` gives
  each order.
* `Masking.IsSNI.isPINIOn`: for one input and one output, SNI gives the notion for all input
  labels and all injective output labels.
* `Masking.IsPINIOn.decode_eq_of_agreeOn`: a limit. If the order is at least the number of output
  domains, the output domains must contain all the input shares that have an influence on the
  secret.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W D E : Type*}

/-- The share indices that have a domain in `A`. -/
def sharesIn [DecidableEq D] (d : Fin n → D) (A : Finset D) : Finset (Fin n) :=
  Finset.univ.filter fun j => d j ∈ A

section SharesIn

variable [DecidableEq D] [DecidableEq E]

/-- A share index is in `sharesIn d A` if and only if its domain is in `A`. -/
@[simp]
theorem mem_sharesIn (d : Fin n → D) (A : Finset D) (j : Fin n) :
    j ∈ sharesIn d A ↔ d j ∈ A := by
  simp [sharesIn]

/-- With the identity labels, the domains are the share indices. -/
@[simp]
theorem sharesIn_id (A : Finset (Fin n)) : sharesIn id A = A := by
  ext j
  simp

/-- More domains have more shares. -/
theorem sharesIn_mono (d : Fin n → D) {A B : Finset D} (h : A ⊆ B) :
    sharesIn d A ⊆ sharesIn d B := by
  intro j hj
  rw [mem_sharesIn] at hj ⊢
  exact h hj

/-- With injective labels, a set of domains has at most one share for each domain. -/
theorem card_sharesIn_le (d : Fin n → D) (hd : Function.Injective d) (A : Finset D) :
    (sharesIn d A).card ≤ A.card := by
  rw [← Finset.card_image_of_injective _ hd]
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  exact (mem_sharesIn d A j).mp hj

end SharesIn

section

variable [Fintype R] [DecidableEq V] [DecidableEq W] [Fintype κ] [DecidableEq D] [DecidableEq E]

/-- `t`-probe-isolating non-interference with share domains.
The label functions `dI` and `dO` give the domain of each input share and of each output share.
See the module documentation. -/
def IsPINIOn (G : Gadget ι κ nI nO V R W) (dI : Fin nI → D) (dO : Fin nO → D) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset D), P.card + A.card ≤ t →
    ∃ B : Finset D, B.card ≤ P.card ∧
      Simulatable (G.obs (P ∪ G.outWiresAt (sharesIn dO A))) (fun _ => sharesIn dI (A ∪ B))

/-- The notion is decidable for finite types. The procedure is exhaustive. -/
instance IsPINIOn.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype D]
    (G : Gadget ι κ nI nO V R W) (dI : Fin nI → D) (dO : Fin nO → D) (t : ℕ) :
    Decidable (IsPINIOn G dI dO t) := by
  unfold IsPINIOn
  infer_instance

omit [Fintype R] [DecidableEq V] in
private theorem outWiresAt_mono (G : Gadget ι κ nI nO V R W) {A B : Finset (Fin nO)}
    (h : A ⊆ B) : G.outWiresAt A ⊆ G.outWiresAt B :=
  G.outWires_mono (Finset.product_subset_product (Finset.Subset.refl _) h)

omit [Fintype R] [DecidableEq V] in
private theorem outWires_subset_outWiresAt (G : Gadget ι κ nI nO V R W)
    {O : Finset (κ × Fin nO)} {A : Finset (Fin nO)} (h : ∀ p ∈ O, p.2 ∈ A) :
    G.outWires O ⊆ G.outWiresAt A :=
  G.outWires_mono fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, h p hp⟩

/-! ### The relation to `IsPINI` -/

/-- With the identity labels, the notion is probe-isolating non-interference. -/
theorem isPINIOn_id_iff {G : Gadget ι κ n n V R W} {t : ℕ} :
    IsPINIOn G id id t ↔ IsPINI G t := by
  have h : sharesIn (id : Fin n → Fin n) = fun A => A := funext sharesIn_id
  unfold IsPINIOn IsPINI
  rw [h]

/-- The same injective labels on the two sides give probe-isolating non-interference.
The names of the domains are not important. -/
theorem isPINIOn_iff_isPINI {G : Gadget ι κ n n V R W} {d : Fin n → D}
    (hd : Function.Injective d) {t : ℕ} : IsPINIOn G d d t ↔ IsPINI G t := by
  constructor
  · intro h P A hP
    obtain ⟨B, hB, hs⟩ := h P (A.image d) (by rwa [Finset.card_image_of_injective _ hd])
    have hA : sharesIn d (A.image d) = A := by
      ext j
      simp [hd.eq_iff]
    refine ⟨sharesIn d B, (card_sharesIn_le d hd B).trans hB, ?_⟩
    rw [hA] at hs
    refine hs.mono fun _ j hj => ?_
    rw [mem_sharesIn, Finset.mem_union] at hj
    rw [Finset.mem_union, mem_sharesIn]
    exact hj.imp_left fun h => hA ▸ (mem_sharesIn d _ j).mpr h
  · intro h P A hP
    obtain ⟨B, hB, hs⟩ := h P (sharesIn d A)
      ((Nat.add_le_add_left (card_sharesIn_le d hd A) _).trans hP)
    refine ⟨B.image d, Finset.card_image_le.trans hB, hs.mono fun _ j hj => ?_⟩
    rw [mem_sharesIn, Finset.mem_union]
    exact (Finset.mem_union.mp hj).imp (mem_sharesIn d A j).mp (Finset.mem_image_of_mem d)

/-- If each output share has its own domain, the notion is a condition on a relation between
output indices and input indices. The function `ρ` gives the input index of an output index. -/
theorem isPINIOn_iff_relation {G : Gadget ι κ nI nO V R W} {ρ : Fin nO → Fin nI}
    (hρ : Function.Injective ρ) {t : ℕ} :
    IsPINIOn G id ρ t ↔ ∀ (P : Finset W) (A : Finset (Fin nO)), P.card + A.card ≤ t →
      ∃ B : Finset (Fin nI), B.card ≤ P.card ∧
        Simulatable (G.obs (P ∪ G.outWiresAt A)) (fun _ => A.image ρ ∪ B) := by
  constructor
  · intro h P A hP
    obtain ⟨B, hB, hs⟩ := h P (A.image ρ) (by rwa [Finset.card_image_of_injective _ hρ])
    rw [sharesIn_id] at hs
    refine ⟨B, hB, hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _)
      (outWiresAt_mono G fun j hj => ?_))⟩
    exact (mem_sharesIn ρ _ j).mpr (Finset.mem_image_of_mem ρ hj)
  · intro h P A hP
    obtain ⟨B, hB, hs⟩ := h P (sharesIn ρ A)
      ((Nat.add_le_add_left (card_sharesIn_le ρ hρ A) _).trans hP)
    refine ⟨B, hB, hs.mono fun _ => ?_⟩
    rw [sharesIn_id]
    refine Finset.union_subset_union (fun i hi => ?_) (Finset.Subset.refl _)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (mem_sharesIn ρ A j).mp hj

/-! ### Basic properties -/

/-- The notion is monotone in the order. -/
theorem IsPINIOn.mono {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D} {dO : Fin nO → D}
    {t t' : ℕ} (h : IsPINIOn G dI dO t) (ht : t' ≤ t) : IsPINIOn G dI dO t' :=
  fun P A hP => h P A (hP.trans ht)

/-- A change of the labels by a function `f` keeps the notion, if `f` does not identify two
domains of output shares. The function `f` can identify domains of input shares. -/
theorem IsPINIOn.relabel {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D} {dO : Fin nO → D}
    {t : ℕ} (h : IsPINIOn G dI dO t) (f : D → E) (hf : Set.InjOn f (Set.range dO)) :
    IsPINIOn G (f ∘ dI) (f ∘ dO) t := by
  intro P A hP
  let A' := (Finset.univ.image dO).filter fun d => f d ∈ A
  have hA' : A'.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn f (fun d hd => (Finset.mem_filter.mp hd).2) ?_
    intro d hd e he hde
    refine hf ?_ ?_ hde
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd).1
      exact ⟨j, hj⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      exact ⟨j, hj⟩
  obtain ⟨B, hB, hs⟩ := h P A' ((Nat.add_le_add_left hA' _).trans hP)
  refine ⟨B.image f, Finset.card_image_le.trans hB,
    (hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _)
      (outWiresAt_mono G fun j hj => ?_))).mono fun _ j hj => ?_⟩
  · rw [mem_sharesIn] at hj ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩
  · rw [mem_sharesIn, Finset.mem_union] at hj ⊢
    exact hj.imp (fun h => (Finset.mem_filter.mp (show dI j ∈ A' from h)).2)
      (Finset.mem_image_of_mem f)

/-- If there are at most `t + 1` domains, then the order `t` gives each order.
For a larger order, the simulator can use all the domains. -/
theorem IsPINIOn.of_card_le [Fintype D] {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D}
    {dO : Fin nO → D} {t : ℕ} (h : IsPINIOn G dI dO t) (hD : Fintype.card D ≤ t + 1) (t' : ℕ) :
    IsPINIOn G dI dO t' := by
  intro P A _
  by_cases ht : P.card + A.card ≤ t
  · exact h P A ht
  · refine ⟨Aᶜ, by rw [Finset.card_compl]; omega, ?_⟩
    have hu : sharesIn dI (A ∪ Aᶜ) = Finset.univ := by
      ext j
      simp
    rw [hu]
    exact simulatable_univ _

/-! ### The relation to non-interference and to probing security -/

/-- Each set of at most `t` probes is simulatable from the input shares of at most as many
domains. The hypothesis `hm` bounds the number of the input shares in `c` domains. -/
theorem IsPINIOn.exists_simulatable_card_le {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D}
    {dO : Fin nO → D} {t : ℕ} (h : IsPINIOn G dI dO t) (m : ℕ → ℕ)
    (hm : ∀ B : Finset D, B.card ≤ t → (sharesIn dI B).card ≤ m B.card) (hmono : Monotone m)
    (P : Finset W) (hP : P.card ≤ t) :
    ∃ S : Finset (Fin nI), S.card ≤ m P.card ∧ Simulatable (G.obs P) (fun _ => S) := by
  obtain ⟨B, hB, hs⟩ := h P ∅ (by simpa)
  rw [Finset.empty_union] at hs
  exact ⟨sharesIn dI B, (hm B (hB.trans hP)).trans (hmono hB),
    hs.restrict_obs Finset.subset_union_left⟩

/-- If each input share has its own domain, the notion gives non-interference.
The condition is necessary, see `Masking.foldTwo_isPINIOn` and `Masking.foldTwo_not_isNI`. -/
theorem IsPINIOn.isNI {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D} {dO : Fin nO → D} {t : ℕ}
    (h : IsPINIOn G dI dO t) (hd : Function.Injective dI) : IsNI G t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h.exists_simulatable_card_le id
    (fun B _ => card_sharesIn_le dI hd B) monotone_id P hP
  exact ⟨fun _ => S, fun _ => hS, hs⟩

/-- Probing security for labels that are not injective: the encoding must be private against the
number of the input shares in `t` domains. -/
theorem IsPINIOn.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {dI : Fin nI → D} {dO : Fin nO → D} {t m : ℕ}
    (h : IsPINIOn G dI dO t) (hm : ∀ B : Finset D, B.card ≤ t → (sharesIn dI B).card ≤ m)
    {enc : Encoding nI V} (henc : enc.IsPrivate m) : IsProbingSecure G enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h.exists_simulatable_card_le (fun _ => m) hm monotone_const P hP
  exact (hs.joint_sharing (fun _ => hS) henc s s').comp Prod.snd

/-! ### The relation to strong non-interference -/

/-- For one input and one output, strong non-interference gives the notion for all input labels
and for all injective output labels. Thus the gadget can go between two sharings with arbitrary
domains. -/
theorem IsSNI.isPINIOn [Unique ι] [Subsingleton κ] {G : Gadget ι κ nI nO V R W} {t : ℕ}
    (h : IsSNI G t) (dI : Fin nI → D) {dO : Fin nO → D} (hd : Function.Injective dO) :
    IsPINIOn G dI dO t := by
  intro P A hP
  have hc : (Finset.univ ×ˢ sharesIn dO A : Finset (κ × Fin nO)).card ≤ A.card := by
    rw [Finset.card_product]
    exact (Nat.mul_le_mul (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
      (card_sharesIn_le dO hd A)).trans_eq (Nat.one_mul _)
  obtain ⟨S, hS, hs⟩ := h P (Finset.univ ×ˢ sharesIn dO A)
    ((Nat.add_le_add_left hc _).trans hP)
  refine ⟨(S default).image dI, Finset.card_image_le.trans (hS _), hs.mono fun i j hj => ?_⟩
  rw [mem_sharesIn, Finset.mem_union]
  rw [Unique.eq_default i] at hj
  exact Or.inr (Finset.mem_image_of_mem dI hj)

/-- Without a common domain, the notion gives strong non-interference, for all numbers of inputs
and outputs. -/
theorem IsPINIOn.isSNI_of_disjoint {G : Gadget ι κ nI nO V R W} {t : ℕ}
    (h : IsPINIOn G (Sum.inl : Fin nI → Fin nI ⊕ Fin nO) Sum.inr t) : IsSNI G t := by
  intro P O hP
  let A : Finset (Fin nI ⊕ Fin nO) := O.image fun p => Sum.inr p.2
  obtain ⟨B, hB, hs⟩ := h P A ((Nat.add_le_add_left Finset.card_image_le _).trans hP)
  refine ⟨fun _ => sharesIn Sum.inl B,
    fun _ => (card_sharesIn_le _ Sum.inl_injective B).trans hB,
    (hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _)
      (outWires_subset_outWiresAt G fun p hp => ?_))).mono fun _ j hj => ?_⟩
  · exact (mem_sharesIn _ _ _).mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · rw [mem_sharesIn, Finset.mem_union] at hj
    rw [mem_sharesIn]
    refine hj.resolve_left fun hA => ?_
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hA
    exact Sum.inr_ne_inl hp

/-- For one input and one output, strong non-interference is the notion without a common
domain. -/
theorem isSNI_iff_isPINIOn_disjoint [Unique ι] [Subsingleton κ] {G : Gadget ι κ nI nO V R W}
    {t : ℕ} : IsSNI G t ↔ IsPINIOn G (Sum.inl : Fin nI → Fin nI ⊕ Fin nO) Sum.inr t :=
  ⟨fun h => h.isPINIOn _ Sum.inr_injective, IsPINIOn.isSNI_of_disjoint⟩

/-! ### A sufficient condition and a limit -/

/-- A gadget in which each wire uses the input shares of one domain only has the notion for each
order. The function `idx` gives the domain of each wire. -/
theorem isPINIOn_of_domain_local (G : Gadget ι κ nI nO V R W) (dI : Fin nI → D)
    (dO : Fin nO → D) (idx : W → D)
    (hwire : ∀ w x x', (∀ i j, dI j = idx w → x i j = x' i j) →
      ∀ r, G.wire w x r = G.wire w x' r)
    (hout : ∀ k j, idx (G.out k j) = dO j) (t : ℕ) : IsPINIOn G dI dO t := by
  intro P A _
  refine ⟨P.image idx, Finset.card_image_le, simulatable_of_pointwise fun x x' hx r => ?_⟩
  funext w
  refine hwire _ _ _ (fun i j hj => hx i j ?_) r
  rw [mem_sharesIn, hj, Finset.mem_union]
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact Or.inr (Finset.mem_image_of_mem _ hw)
  · obtain ⟨⟨k, l⟩, hl, hw⟩ := Finset.mem_image.mp hw
    rw [← hw, hout]
    exact Or.inl ((mem_sharesIn dO A l).mp (Finset.mem_product.mp hl).2)

/-- A limit of the notion for a correct gadget. If the order `t` is at least the number of the
output domains, then the input shares in the output domains fix the decoded result.
Thus these domains must contain all the input shares that have an influence on the secret. -/
theorem IsPINIOn.decode_eq_of_agreeOn [Nonempty R] {G : Gadget ι κ nI nO V R W}
    {dI : Fin nI → D} {dO : Fin nO → D} {t : ℕ} (h : IsPINIOn G dI dO t)
    (ht : (Finset.univ.image dO).card ≤ t) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hG : Implements G encIn encOut f) {x x' : ι → Fin nI → V}
    (hx : ∀ i j, (∃ l, dO l = dI j) → x i j = x' i j) :
    f (fun i => encIn.decode (x i)) = f (fun i => encIn.decode (x' i)) := by
  obtain ⟨B, hB, hs⟩ := h ∅ (Finset.univ.image dO) (by simpa using ht)
  have hB : B = ∅ := Finset.card_eq_zero.mp (by simpa using hB)
  subst B
  have ha : AgreeOn (fun _ => sharesIn dI (Finset.univ.image dO ∪ ∅)) x x' := by
    intro i j hj
    rw [mem_sharesIn, Finset.union_empty] at hj
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hj
    exact hx i j ⟨l, hl⟩
  obtain ⟨e, he⟩ := (hs x x' ha).exists_equiv
  obtain ⟨r⟩ := ‹Nonempty R›
  funext k
  rw [← hG x r k, ← hG x' (e r) k]
  congr 1
  funext j
  have hw : G.out k j ∈ ∅ ∪ G.outWiresAt (sharesIn dO (Finset.univ.image dO)) := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, j), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (mem_sharesIn _ _ _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  exact (congrFun (he r) ⟨_, hw⟩).symm

end

/-! ### The condition in the relation to non-interference is necessary -/

/-- The gadget that adds the two shares of its input. It has one output share. -/
def foldTwo (V : Type*) [Add V] : Gadget (Fin 1) (Fin 1) 2 1 V Unit (Fin 1) where
  wire _ x _ := x 0 0 + x 0 1
  out _ _ := 0

/-- With one domain for the three shares, the gadget `foldTwo` has the notion for each order. -/
theorem foldTwo_isPINIOn (V : Type*) [Add V] [DecidableEq V] (t : ℕ) :
    IsPINIOn (foldTwo V) (fun _ => ()) (fun _ => ()) t := by
  refine isPINIOn_of_domain_local _ _ _ (fun _ => ()) (fun _ x x' h _ => ?_) (fun _ _ => rfl) t
  change x 0 0 + x 0 1 = x' 0 0 + x' 0 1
  rw [h 0 0 rfl, h 0 1 rfl]

/-- The gadget `foldTwo` is not non-interfering: one probe needs two input shares. -/
theorem foldTwo_not_isNI (V : Type*) [AddCommGroup V] [DecidableEq V] [Nontrivial V] :
    ¬ IsNI (foldTwo V) 1 := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {0} (by simp)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S 0 := by
    by_contra hn
    push Not at hn
    have := hS 0
    rw [Finset.eq_univ_iff_forall.mpr hn] at this
    simp at this
  have ha : AgreeOn S (fun _ _ => 0) (fun _ l => if l = j then v else 0) := by
    intro i l hl
    rw [Subsingleton.elim i 0] at hl
    exact (ite_eq_right (fun e : l = j => hj (e ▸ hl))).symm
  obtain ⟨e, he⟩ := (hs _ _ ha).exists_equiv
  have he := congrFun (he ()) ⟨0, by simp⟩
  change (if (0 : Fin 2) = j then v else 0) + (if (1 : Fin 2) = j then v else 0) = 0 + 0 at he
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl <;> simp at he <;> exact hv he

end Masking
