/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.Network

/-!
# Composition of non-interfering gadgets

Non-interference is not closed under fan-out. Thus a composition theorem needs a condition on
the graph of the network. This file has two conditions.

* `Masking.Network.SingleUse`: each sharing has at most one use that is not the input of a
  `t`-SNI refresh. The theorems with this condition also need that each cell has at most one
  output sharing.
* `Masking.Network.SinglePath`: from each vertex (a network input or a cell) to each cell there
  is at most one path that does not go through a strong cell. A strong cell is a cell that the
  user marks. The theorems with this condition need that each marked cell is `t`-SNI. They permit
  cells with two or more outputs.

For cells with at most one output, the first condition gives the second condition
(`Masking.Network.SingleUse.singlePath`). The converse is false
(`Masking.sumProduct_not_singleUse`, `Masking.sumProduct_singlePath`).

## Main statements

* `Masking.Network.simulate`: the propagation of probes through a network.
* `Masking.Network.isNI`: a network of `t`-NI cells is `t`-NI if each cell has at most one output
  sharing and the network has the condition `SingleUse`.
* `Masking.Network.isNI_of_singlePath`: a network of `t`-NI cells is `t`-NI if the network has the
  condition `SinglePath` and each marked cell is `t`-SNI.
* `Masking.Network.isSNI`, `Masking.Network.isSNI_of_singlePath`: with the same hypotheses, the
  network is `t`-SNI if each selected output is an output of a `t`-SNI cell.

## Relation to the source

`SingleUse`, `Cell.IsRefresh` and `SinglePath` are variants of the conditions in Propositions 1
and 7 of Cassiers and Standaert. The comparison with the text and the figures of the source was not
examined in full. No Lean theorem connects these definitions with the graphs of the source. The
definitions have these properties:

* `SingleUse` counts the input ports of the cells only. It does not count a connection to a network
  output.
* `Cell.IsRefresh` means `t`-SNI with at most one input. It permits a cell without an input. It
  does not say that the cell keeps the secret (see `Masking.Cell.KeepsSecret`).
* The mark in `SinglePath` is a function of the cell. Thus two equal copies of a cell in one
  network have the same mark.

## References

* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
-/

@[expose] public section

namespace Masking

/-! ### Sums over sets of output shares -/

/-- Divide a set of shares of `κ ⊕ β` into the shares of `κ` and the shares of `β`. -/
theorem exists_split_shares {κ β : Type*} {n : ℕ} (T : Finset ((κ ⊕ β) × Fin n)) :
    ∃ (T₁ : Finset (κ × Fin n)) (T₂ : Finset (β × Fin n)),
      (∀ k j, (Sum.inl k, j) ∈ T ↔ (k, j) ∈ T₁) ∧ (∀ b j, (Sum.inr b, j) ∈ T ↔ (b, j) ∈ T₂) ∧
      ∀ g : κ ⊕ β → ℕ,
        ∑ p ∈ T, g p.1 = ∑ p ∈ T₁, g (.inl p.1) + ∑ p ∈ T₂, g (.inr p.1) := by
  let e := Equiv.sumProdDistrib κ β (Fin n)
  have hm (q) : q ∈ T.map e.toEmbedding ↔ e.symm q ∈ T := by
    rw [Finset.mem_map_equiv]
  refine ⟨(T.map e.toEmbedding).toLeft, (T.map e.toEmbedding).toRight, ?_, ?_, ?_⟩
  · intro k j
    rw [Finset.mem_toLeft, hm]
    rfl
  · intro b j
    rw [Finset.mem_toRight, hm]
    rfl
  · intro g
    have h : ∑ p ∈ T, g p.1 = ∑ q ∈ T.map e.toEmbedding, g (e.symm q).1 := by
      simp [Finset.sum_map]
    rw [h, ← Finset.toLeft_disjSum_toRight (u := T.map e.toEmbedding), Finset.sum_disjSum]
    simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
    rfl

/-- A sum over the union of a set and of a finite family of images is at most the sum of all
parts. -/
theorem sum_union_biUnion_image_le {α κ : Type*} {n : ℕ} [Fintype α] [DecidableEq κ]
    (T : Finset (κ × Fin n)) (U : α → Finset (Fin n)) (f : α → κ) (g : κ → ℕ) :
    ∑ p ∈ T ∪ Finset.univ.biUnion (fun a => (U a).image fun j => (f a, j)), g p.1 ≤
      ∑ p ∈ T, g p.1 + ∑ a, (U a).card * g (f a) := by
  classical
  have hu (A B : Finset (κ × Fin n)) :
      ∑ p ∈ A ∪ B, g p.1 ≤ ∑ p ∈ A, g p.1 + ∑ p ∈ B, g p.1 := by
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  refine (hu _ _).trans (Nat.add_le_add_left ?_ _)
  have hs (s : Finset α) :
      ∑ p ∈ s.biUnion (fun a => (U a).image fun j => (f a, j)), g p.1 ≤
        ∑ a ∈ s, (U a).card * g (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      refine (hu _ _).trans (Nat.add_le_add ?_ ih)
      rw [Finset.sum_image (fun i _ j _ h => (Prod.mk.inj h).2)]
      simp
  exact hs _

namespace Network

variable {V : Type} {n : ℕ} {ι κ μ : Type}

/-! ### Paths -/

/-- The vertices of a network: the network inputs and the cells. -/
def Vertex : {κ : Type} → Network V n ι κ → Type
  | _, .nil => ι
  | _, .snoc N _ _ => N.Vertex ⊕ Unit

/-- The number of paths from a vertex to a sharing that do not go through a strong cell.
The function `strong` marks the strong cells.

* A path from a network input to the sharing of the same input has no cell.
* A path from a cell to each output of the same cell has no other cell.
* A path to an output of a different cell `C` is a path to one of the inputs of `C`, if `C` is not
  strong. No path goes through a strong cell. -/
def paths [DecidableEq ι] (strong : Cell V n → Bool) :
    {κ : Type} → (N : Network V n ι κ) → N.Vertex → κ → ℕ
  | _, .nil => fun (i k : ι) => if i = k then 1 else 0
  | _, .snoc N C f => fun u k =>
    match u, k with
    | .inl u, .inl k => N.paths strong u k
    | .inl u, .inr _ => if strong C then 0 else ∑ a, N.paths strong u (f a)
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => 1

/-- For each vertex `u` and each cell `C`, at most one path goes from `u` to an input of `C`.
The path does not go through a strong cell. It can end at a strong cell. -/
def SinglePath [DecidableEq ι] (strong : Cell V n → Bool) :
    {κ : Type} → Network V n ι κ → Prop
  | _, .nil => True
  | _, .snoc N _ f => N.SinglePath strong ∧ ∀ u, ∑ a, N.paths strong u (f a) ≤ 1

/-- The number of vertices of a network is finite. -/
instance fintypeVertex [Fintype ι] : {κ : Type} → (N : Network V n ι κ) → Fintype N.Vertex
  | _, .nil => inferInstanceAs (Fintype ι)
  | _, .snoc N _ _ =>
    have := N.fintypeVertex
    inferInstanceAs (Fintype (N.Vertex ⊕ Unit))

/-- The condition on the paths is decidable. -/
instance SinglePath.decidable [Fintype ι] [DecidableEq ι] (strong : Cell V n → Bool) :
    {κ : Type} → (N : Network V n ι κ) → Decidable (N.SinglePath strong)
  | _, .nil => inferInstanceAs (Decidable True)
  | _, .snoc N _ f =>
    have := SinglePath.decidable strong N
    inferInstanceAs (Decidable (N.SinglePath strong ∧ ∀ u, ∑ a, N.paths strong u (f a) ≤ 1))

variable [DecidableEq V]

/-! ### The propagation of probes -/

/-- **Propagation of probes.** This is the induction for all composition theorems of this file.

`P` is the set of probed wires. `T` is a set of output shares that a later part of a circuit
needs. The sum `∑ p ∈ T, N.paths strong u p.1` is the number of these shares, with one count for
each path from the vertex `u`. It is at most `D` for each `u`. `O` is a set of output shares of
`t`-SNI cells. The shares in `O` have no cost for the network inputs. -/
theorem simulate [DecidableEq ι] {t : ℕ} (strong : Cell V n → Bool) (N : Network V n ι κ)
    (hNI : ∀ C ∈ N.cells, C.IsNI t) (hS : ∀ C ∈ N.cells, strong C = true → C.IsSNI t)
    (hN : N.SinglePath strong) (P : Finset N.Wire) (T O E : Finset (κ × Fin n)) (D : ℕ)
    (hT : ∀ u, ∑ p ∈ T, N.paths strong u p.1 ≤ D)
    (hO : ∀ p ∈ O, ∃ C, N.producer p.1 = some C ∧ C.IsSNI t)
    (hE : ∀ p ∈ E, p ∈ T ∨ p ∈ O) (hc : P.card + D + O.card ≤ t) :
    ∃ S : ι → Finset (Fin n), (∀ i, (S i).card ≤ P.card + D) ∧
      Simulatable (N.toGadget.obs (P ∪ N.toGadget.outWires E)) S := by
  classical
  induction N generalizing D with
  | nil =>
    change Finset (ι × Fin n) at P
    refine ⟨fun i => (P.filter (·.1 = i)).image Prod.snd ∪
      (T.filter (i = ·.1)).image Prod.snd, fun i => ?_, ?_⟩
    · have h₁ : ((P.filter (·.1 = i)).image Prod.snd).card ≤ P.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have h₂ : ((T.filter (i = ·.1)).image Prod.snd).card ≤ D := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_filter]
        exact hT i
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
    · refine simulatable_of_pointwise fun x x' hx _ => funext fun w => ?_
      refine hx w.1.1 w.1.2 ?_
      rcases Finset.mem_union.mp w.2 with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨w.1, Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩)
      · obtain ⟨p, hp, hw⟩ := Finset.mem_image.mp hw
        have hw : p = w.1 := hw
        rcases hE p hp with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨h, by rw [hw]⟩, by rw [hw]⟩)
        · obtain ⟨C, hC, _⟩ := hO p h
          cases hC
  | @snoc κ N C f ih =>
    change Finset (N.Wire ⊕ C.Wire) at P
    replace hc : P.card + D + O.card ≤ t := hc
    obtain ⟨hNI', hC⟩ := (forall_cells_snoc (p := fun D => D.IsNI t)).mp hNI
    obtain ⟨hS', hCS⟩ := (forall_cells_snoc (p := fun D => strong D = true → D.IsSNI t)).mp hS
    obtain ⟨hN', hf⟩ := hN
    have hP := Finset.card_toLeft_add_card_toRight (u := P)
    obtain ⟨T₁, T₂, hT₁, hT₂, hTs⟩ := exists_split_shares T
    obtain ⟨O₁, O₂, hO₁, hO₂, hOs⟩ := exists_split_shares O
    have hOc : O.card = O₁.card + O₂.card := by simpa using hOs fun _ => 1
    have hT₂c : T₂.card ≤ D := by
      have h := hT (.inr ())
      rw [hTs] at h
      simpa [paths] using h
    -- The simulation of the last cell.
    obtain ⟨U, hU, hs⟩ : ∃ U : C.In → Finset (Fin n),
        (∀ a, (U a).card ≤ P.toRight.card + if strong C then 0 else T₂.card) ∧
        Simulatable (C.gadget.obs (P.toRight ∪ C.gadget.outWires (T₂ ∪ O₂))) U := by
      have hu := Finset.card_union_le T₂ O₂
      by_cases hsni : C.IsSNI t
      · obtain ⟨U, hU, hs⟩ := hsni P.toRight (T₂ ∪ O₂) (by omega)
        exact ⟨U, fun a => (hU a).trans (Nat.le_add_right _ _), hs⟩
      · have he : O₂ = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun p hp => hsni ?_
          obtain ⟨C', hC', h⟩ := hO (.inr p.1, p.2) ((hO₂ p.1 p.2).mpr hp)
          cases hC'
          exact h
        have hst : ¬ strong C = true := fun h => hsni (hCS h)
        have hq := Finset.card_union_le P.toRight (C.gadget.outWires T₂)
        have hw := C.gadget.card_outWires_le T₂
        obtain ⟨U, hU, hs⟩ := hC (P.toRight ∪ C.gadget.outWires T₂) (by omega)
        refine ⟨U, fun a => ?_, by rw [he, Finset.union_empty]; exact hs⟩
        have := hU a
        simp only [hst, Bool.false_eq_true, ite_false]
        omega
    -- The shares that the last cell needs are a part of the demand for the network `N`.
    let T' := T₁ ∪ Finset.univ.biUnion (fun a => (U a).image fun j => (f a, j))
    have hT' : ∀ u, ∑ p ∈ T', N.paths strong u p.1 ≤ P.toRight.card + D := by
      intro u
      refine (sum_union_biUnion_image_le T₁ U f _).trans ?_
      have h := hT (.inl u)
      rw [hTs] at h
      simp only [paths, Finset.sum_const, smul_eq_mul] at h
      have hle : ∑ a, (U a).card * N.paths strong u (f a) ≤
          (P.toRight.card + if strong C then 0 else T₂.card) *
            ∑ a, N.paths strong u (f a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hU a)
      have h1 := Nat.mul_le_mul_left P.toRight.card (hf u)
      rw [Nat.add_mul] at hle
      split at hle <;> rename_i hst
      · simp only [hst, ite_true, Nat.mul_zero, Nat.zero_mul] at h hle
        omega
      · simp only [hst, Bool.false_eq_true, ite_false] at h hle
        omega
    obtain ⟨S, hS, hs'⟩ := ih hNI' hS' hN' P.toLeft T' O₁ (T' ∪ O₁) (P.toRight.card + D) hT'
      (fun p hp => hO (.inl p.1, p.2) ((hO₁ p.1 p.2).mpr hp))
      (fun p hp => Finset.mem_union.mp hp) (by omega)
    have hSc (i : ι) : (S i).card ≤ P.card + D := by
      have := hS i
      omega
    refine ⟨S, hSc, Simulatable.append hs' hs ?_ ?_ ?_⟩
    · intro b j hj
      exact Finset.mem_union.mpr ((hE _ hj).imp (hT₂ b j).mp (hO₂ b j).mp)
    · intro k j hj
      exact Finset.mem_union.mpr ((hE _ hj).imp
        (fun h => Finset.mem_union_left _ ((hT₁ k j).mp h)) (hO₁ k j).mp)
    · intro a j hj
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hj⟩))

/-! ### Networks with at most one path -/

/-- **NI composition for networks with at most one path.** A network of `t`-NI cells is `t`-NI
if at most one path goes from each vertex to each cell. The paths do not go through strong cells,
and each strong cell is `t`-SNI. -/
theorem isNI_of_singlePath [DecidableEq ι] (N : Network V n ι κ) {t : ℕ}
    (strong : Cell V n → Bool) (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hS : ∀ C ∈ N.cells, strong C = true → C.IsSNI t) (hN : N.SinglePath strong) :
    IsNI N.toGadget t := by
  intro P hP
  obtain ⟨S, hc, hs⟩ := N.simulate strong hNI hS hN P ∅ ∅ ∅ 0 (by simp) (by simp) (by simp)
    (by simpa using hP)
  exact ⟨S, hc, hs.restrict_obs Finset.subset_union_left⟩

/-- **SNI composition for networks with at most one path.** If each selected output is an output
of a `t`-SNI cell, the network is `t`-SNI. -/
theorem isSNI_of_singlePath [DecidableEq ι] (N : Network V n ι κ) {t : ℕ}
    (strong : Cell V n → Bool) (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hS : ∀ C ∈ N.cells, strong C = true → C.IsSNI t) (hN : N.SinglePath strong)
    (g : μ → κ) (hg : ∀ m, ∃ C, N.producer (g m) = some C ∧ C.IsSNI t) :
    IsSNI (N.select g) t := by
  classical
  intro P O hP
  have hO : (O.image fun p => (g p.1, p.2)).card ≤ O.card := Finset.card_image_le
  replace hP : P.card + O.card ≤ t := hP
  obtain ⟨S, hc, hs⟩ := N.simulate strong hNI hS hN P ∅ (O.image fun p => (g p.1, p.2))
    (O.image fun p => (g p.1, p.2)) 0 (by simp)
    (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact hg q.1)
    (fun p hp => .inr hp) (by omega)
  refine ⟨S, hc, hs.restrict_obs (Finset.union_subset_union (Finset.Subset.refl _) ?_)⟩
  intro w hw
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
  exact N.toGadget.out_mem_outWires (Finset.mem_image_of_mem (fun p => (g p.1, p.2)) hp)

/-! ### Networks with at most one use -/

/-- Each sharing has at most one use that is not the input of a `t`-SNI refresh: two such uses of
the same sharing are the same edge. A use is an input port of a cell. A connection to a network
output is not a use. -/
def SingleUse (N : Network V n ι κ) (t : ℕ) : Prop :=
  ∀ e e' : N.Edge, N.source e = N.source e' → ¬ (N.target e).IsRefresh t →
    ¬ (N.target e').IsRefresh t → e = e'

/-- The condition on the uses is decidable. The procedure decides if each cell is a refresh.
It is usable for very small cells only. -/
instance SingleUse.decidable [Fintype V] [DecidableEq κ] (N : Network V n ι κ) (t : ℕ) :
    Decidable (N.SingleUse t) :=
  inferInstanceAs (Decidable (∀ e e' : N.Edge, N.source e = N.source e' →
    ¬ (N.target e).IsRefresh t → ¬ (N.target e').IsRefresh t → e = e'))

omit [DecidableEq V] in
/-- If at most one term is not zero and each term is at most one, the sum is at most one. -/
private theorem sum_le_one {α : Type*} [Fintype α] (g : α → ℕ) (h₁ : ∀ a, g a ≤ 1)
    (h : ∀ a b, g a ≠ 0 → g b ≠ 0 → a = b) : ∑ a, g a ≤ 1 := by
  by_cases h₀ : ∃ a, g a ≠ 0
  · obtain ⟨a, ha⟩ := h₀
    rw [Finset.sum_eq_single a (fun b _ hb => by
      by_contra hn
      exact hb (h b a hn ha)) (fun h => (h (Finset.mem_univ a)).elim)]
    exact h₁ a
  · push Not at h₀
    simp [h₀]

/-- In a network with at most one use of each sharing, the paths from one vertex go to at most one
sharing that has no use. -/
private theorem SingleUse.aux [DecidableEq ι] (strong : Cell V n → Bool) {t : ℕ}
    (hs : ∀ C, strong C = true ↔ C.IsRefresh t) (N : Network V n ι κ)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (h : N.SingleUse t) :
    N.SinglePath strong ∧ ∀ u, (∀ k, N.paths strong u k ≤ 1) ∧
      ∀ k k', (∀ e, N.source e = k → (N.target e).IsRefresh t) →
        (∀ e, N.source e = k' → (N.target e).IsRefresh t) →
        N.paths strong u k ≠ 0 → N.paths strong u k' ≠ 0 → k = k' := by
  induction N with
  | nil =>
    refine ⟨trivial, fun u => ⟨fun k => ?_, fun k k' _ _ hk hk' => ?_⟩⟩
    · simp only [paths]
      split <;> omega
    · simp only [paths, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk hk'
      exact hk.symm.trans hk'
  | @snoc κ N C f ih =>
    obtain ⟨hOut', hC⟩ := (forall_cells_snoc (p := fun D => Subsingleton D.Out)).mp hOut
    have hN : N.SingleUse t := fun e e' he h₁ h₂ =>
      Sum.inl_injective (h (.inl e) (.inl e') (congrArg Sum.inl he) h₁ h₂)
    obtain ⟨hp, hu⟩ := ih hOut' hN
    -- An input of a cell that is not a refresh has no other use.
    have hfree (hr : ¬ C.IsRefresh t) (a : C.In) (e : N.Edge) (he : N.source e = f a) :
        (N.target e).IsRefresh t := by
      by_contra hn
      have := h (.inl e) (.inr a) (congrArg Sum.inl he) hn hr
      cases this
    have hsum (u : N.Vertex) : ∑ a, N.paths strong u (f a) ≤ 1 := by
      refine sum_le_one _ (fun a => (hu u).1 (f a)) fun a b ha hb => ?_
      by_cases hr : C.IsRefresh t
      · exact hr.1.elim a b
      · have he := (hu u).2 (f a) (f b) (hfree hr a) (hfree hr b) ha hb
        exact Sum.inr_injective (h (.inr a) (.inr b) (congrArg Sum.inl he) hr hr)
    refine ⟨⟨hp, hsum⟩, ?_⟩
    rintro (u | u)
    · -- A sharing `k` without a use and a new output cannot both have a path.
      have hmix (k : κ) (b : C.Out)
          (hk : ∀ e, (N.snoc C f).source e = .inl k → ((N.snoc C f).target e).IsRefresh t)
          (h₁ : (N.snoc C f).paths strong (.inl u) (.inl k) ≠ 0)
          (h₂ : (N.snoc C f).paths strong (.inl u) (.inr b) ≠ 0) : False := by
        simp only [paths] at h₁ h₂
        split at h₂ <;> rename_i hst
        · exact h₂ rfl
        · have hr : ¬ C.IsRefresh t := fun hr => hst ((hs C).mpr hr)
          obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
          have he := (hu u).2 k (f a) (fun e he => hk (.inl e) (congrArg Sum.inl he))
            (hfree hr a) h₁ ha
          exact hr (hk (.inr a) (congrArg Sum.inl he.symm))
      refine ⟨?_, ?_⟩
      · rintro (k | b)
        · exact (hu u).1 k
        · simp only [paths]
          split
          · omega
          · exact hsum u
      · rintro (k | b) (k' | b') hk hk' h₁ h₂
        · exact congrArg Sum.inl ((hu u).2 k k'
            (fun e he => hk (.inl e) (congrArg Sum.inl he))
            (fun e he => hk' (.inl e) (congrArg Sum.inl he)) h₁ h₂)
        · exact (hmix k b' hk h₁ h₂).elim
        · exact (hmix k' b hk' h₂ h₁).elim
        · exact congrArg Sum.inr (hC.elim b b')
    · refine ⟨?_, ?_⟩
      · rintro (k | b) <;> simp [paths]
      · rintro (k | b) (k' | b') _ _ h₁ h₂
        · exact (h₁ rfl).elim
        · exact (h₁ rfl).elim
        · exact (h₂ rfl).elim
        · exact congrArg Sum.inr (hC.elim b b')

/-- At most one use of each sharing gives at most one path, for cells with at most one output.
The strong cells are the refresh cells. -/
theorem SingleUse.singlePath [DecidableEq ι] {N : Network V n ι κ} {t : ℕ} (h : N.SingleUse t)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (strong : Cell V n → Bool)
    (hs : ∀ C, strong C = true ↔ C.IsRefresh t) : N.SinglePath strong :=
  (SingleUse.aux strong hs N hOut h).1

/-- **NI composition.** A network of `t`-NI cells is `t`-NI if each cell has at most one output
sharing and each sharing has at most one use that is not the input of a `t`-SNI refresh.
The statement has the form of Proposition 1 of the source, with the definitions of this file. -/
theorem isNI [DecidableEq ι] (N : Network V n ι κ) {t : ℕ} (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (hN : N.SingleUse t) : IsNI N.toGadget t := by
  classical
  exact N.isNI_of_singlePath (fun C => decide (C.IsRefresh t)) hNI
    (fun C _ h => (of_decide_eq_true h).2) (hN.singlePath hOut _ fun C => decide_eq_true_iff)

/-- **SNI composition.** With the hypotheses of `Masking.Network.isNI` (also at most one output
sharing for each cell), the network is `t`-SNI if each selected output is an output of a `t`-SNI
cell. -/
theorem isSNI [DecidableEq ι] (N : Network V n ι κ) {t : ℕ} (hNI : ∀ C ∈ N.cells, C.IsNI t)
    (hOut : ∀ C ∈ N.cells, Subsingleton C.Out) (hN : N.SingleUse t) (g : μ → κ)
    (hg : ∀ m, ∃ C, N.producer (g m) = some C ∧ C.IsSNI t) : IsSNI (N.select g) t := by
  classical
  exact N.isSNI_of_singlePath (fun C => decide (C.IsRefresh t)) hNI
    (fun C _ h => (of_decide_eq_true h).2) (hN.singlePath hOut _ fun C => decide_eq_true_iff) g hg

end Network

end Masking
