/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Support
public import Mathlib.Data.Finset.Powerset

/-!
# Bounded probe sets and the simulation checks

The internal probe count determines the simulation budget. For SNI the budget stays
fixed when adding output probes. For PINI the selected output indices also affect
the allowed input shares.
-/

@[expose] public section

namespace Masking.FastCheck

variable {ι κ A : Type*} {V R W : Type} {n o a m q : ℕ}

/-- Quantify over the entries of a finite set using its own enumeration. -/
def allIn (s : Finset A) (f : A → Bool) : Bool :=
  decide (∀ x ∈ s, f x = true)

/-- Test all subsets of the specified size. -/
def exactSize [Fintype A] (k : ℕ) (f : Finset A → Bool) : Bool :=
  allIn (Finset.univ.powersetCard k) f

/-- The check succeeds exactly when every subset of size `k` passes. -/
theorem exactSize_iff [Fintype A] (k : ℕ) (f : Finset A → Bool) :
    exactSize k f = true ↔ ∀ s, s.card = k → f s = true := by
  simp [exactSize, allIn]

/-- Test the possible sizes up to a bound. -/
def upTo [Fintype A] (t : ℕ) (f : Finset A → Bool) : Bool :=
  (List.range (min t (Fintype.card A) + 1)).all fun k => exactSize k f

/-- The check succeeds exactly when every subset of size at most `t` passes. -/
theorem upTo_iff [Fintype A] (t : ℕ) (f : Finset A → Bool) :
    upTo t f = true ↔ ∀ s, s.card ≤ t → f s = true := by
  simp only [upTo, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, exactSize_iff]
  exact ⟨fun h s hs => h s.card (le_min hs s.card_le_univ) s rfl,
    fun h _ hk s he => h s (he.le.trans (hk.trans (min_le_left _ _)))⟩

/-- A predicate closed under restriction needs only the largest feasible sets. -/
theorem maximal_iff [Fintype A] (t : ℕ) (f : Finset A → Bool) (p : Finset A → Prop)
    (hf : ∀ s, f s = true ↔ p s)
    (hp : ∀ s u, s ⊆ u → p u → p s) :
    exactSize (min t (Fintype.card A)) f = true ↔ ∀ s, s.card ≤ t → p s := by
  rw [exactSize_iff]
  constructor
  · intro h s hs
    obtain ⟨u, hsu, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
      (le_min hs s.card_le_univ) (min_le_right _ _)
    exact hp s u hsu ((hf u).mp (h u hu))
  · exact fun h s hs => (hf s).mpr (h s (hs.le.trans (min_le_left _ _)))

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- A function that computes the least simulation set for each joint observation. -/
structure Support (G : Gadget ι κ n o V R W) where
  /-- The number of input sharings. -/
  arity : ℕ
  /-- The vector position of an input. -/
  index : ι ≃ Fin arity
  /-- The shares needed from each input. -/
  need : Finset W → Vector (Finset (Fin n)) arity
  /-- A simulator can use any superset of these shares. -/
  correct : ∀ P S, Simulatable (G.obs P) S ↔ ∀ i, (need P)[(index i).val] ⊆ S i

variable [Fintype ι] {G : Gadget ι κ n o V R W}

/-- Precompute every wire for each input and random assignment.
Reuse the rows and the reset pairs for each probe set. -/
def prepare {T : Type} [Inhabited V] [DecidableEq ι] (G : Gadget ι κ n o V R W)
    (idx : ι ≃ Fin a) (e : (ι → Fin n → V) ≃ Fin m) (digit : V ≃ Fin q)
    (rand : Samples R) (wires : Samples W) (run : (ι → Fin n → V) → R → T) (read : T → W → V)
    (hrun : ∀ x r w, read (run x r) w = G.wire w x r) : Support G :=
  let rows := Vector.ofFn fun j => rand.values.map (run (e.symm j))
  let links := edges idx e
  let dist (P : Finset W) :=
    let ws : Samples P := wires.select (· ∈ P)
    Vector.ofFn fun j : Fin m => frequencies digit read P ws rows[j.val]
  { arity := a
    index := idx
    need := fun P =>
      let v := dist P
      Vector.ofFn fun i => support links v (idx.symm i)
    correct := by
      intro P S
      simp only [Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
      apply simulatable_iff_support idx e (G.obs P) (dist P) _ S
      intro x y
      simp only [dist, rows, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, frequencies_eq,
        hrun]
      rfl }

namespace Support

/-- Compute the least simulation family indexed by the original inputs. -/
def least (s : Support G) (P : Finset W) : ι → Finset (Fin n) :=
  let needed := s.need P
  fun i => needed[(s.index i).val]

omit [DecidableEq W] [Fintype ι] in
/-- A family permits simulation exactly when it contains the computed family. -/
theorem simulatable_iff (s : Support G) (P : Finset W) (S : ι → Finset (Fin n)) :
    Simulatable (G.obs P) S ↔ ∀ i, s.least P i ⊆ S i :=
  s.correct P S

omit [DecidableEq W] in
/-- The computed family equals the intrinsic least family of the observation. -/
theorem least_eq (s : Support G) (P : Finset W) : s.least P = leastShares (G.obs P) := by
  funext i
  exact Finset.Subset.antisymm
    ((s.simulatable_iff P _).mp (simulatable_leastShares _) i)
    ((simulatable_iff_leastShares _ _).mp
      ((s.simulatable_iff P _).mpr fun _ => Finset.Subset.refl _) i)

omit [DecidableEq W] in
private theorem budget_iff (s : Support G) (P : Finset W) (b : ℕ) :
    decide (∀ i, ((s.need P)[(s.index i).val]).card ≤ b) = true ↔
      ∃ S, (∀ i, (S i : Finset (Fin n)).card ≤ b) ∧ Simulatable (G.obs P) S := by
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨fun i => (s.need P)[(s.index i).val], h,
      (s.correct _ _).mpr fun _ => Finset.Subset.refl _⟩
  · rintro ⟨S, hS, hs⟩ i
    exact (Finset.card_le_card ((s.correct _ _).mp hs i)).trans (hS i)

variable [Fintype W]

/-- Check the separate input budgets for NI. -/
def ni (s : Support G) (t : ℕ) : Bool :=
  upTo t fun P : Finset W =>
    let needed := s.need P
    decide (∀ i, (needed[(s.index i).val]).card ≤ P.card)

omit [DecidableEq W] in
/-- The NI budget check is exact. -/
theorem ni_iff (s : Support G) (t : ℕ) : s.ni t = true ↔ IsNI G t := by
  simp only [ni, upTo_iff, budget_iff, IsNI]

variable [Fintype κ]

/-- Check SNI at each internal probe count and the largest allowed output count. -/
def sni (s : Support G) (t : ℕ) : Bool :=
  upTo t fun P : Finset W =>
    exactSize (min (t - P.card) (Fintype.card (κ × Fin o))) fun O : Finset (κ × Fin o) =>
      let needed := s.need (P ∪ G.outWires O)
      decide (∀ i, (needed[(s.index i).val]).card ≤ P.card)

/-- The SNI check covers every output set by restriction. -/
theorem sni_iff (s : Support G) (t : ℕ) : s.sni t = true ↔ IsSNI G t := by
  unfold sni
  rw [upTo_iff]
  let good (P : Finset W) (O : Finset (κ × Fin o)) : Prop :=
    ∃ S : ι → Finset (Fin n), (∀ i, (S i).card ≤ P.card) ∧
      Simulatable (G.obs (P ∪ G.outWires O)) S
  have step (P : Finset W) := maximal_iff (t - P.card)
    (fun O => decide (∀ i, ((s.need (P ∪ G.outWires O))[(s.index i).val]).card ≤ P.card))
    (good P) (fun _ => s.budget_iff _ _) (by
      rintro O U h ⟨S, hS, hs⟩
      exact ⟨S, hS, hs.restrict_obs
        (Finset.union_subset_union (Finset.Subset.refl _) (G.outWires_mono h))⟩)
  constructor
  · intro h P O ho
    exact (step P).mp (h P (by omega)) O (by omega)
  · intro h P hp
    exact (step P).mpr fun O ho => h P O (by omega)

variable {H : Gadget ι κ n n V R W}

/-- Range over feasible output index sets and stop on failure.
Count the union of all required indices outside the selected output indices. -/
def pini (s : Support H) (t : ℕ) : Bool :=
  upTo t fun P : Finset W =>
    upTo (t - P.card) fun A : Finset (Fin n) =>
      let needed := s.need (P ∪ H.outWiresAt A)
      let common := Finset.univ.biUnion fun i => needed[(s.index i).val]
      decide ((common \ A).card ≤ P.card)

/-- The PINI check uses the least possible additional set of common indices. -/
theorem pini_iff (s : Support H) (t : ℕ) : s.pini t = true ↔ IsPINI H t := by
  simp only [pini, upTo_iff, decide_eq_true_eq]
  constructor
  · intro h P A ha
    refine ⟨_, h P (by omega) A (by omega), (s.correct _ _).mpr ?_⟩
    intro i j hj
    by_cases hm : j ∈ A
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩, hm⟩)
  · intro h P hp A ha
    obtain ⟨B, hb, hs⟩ := h P A (by omega)
    apply le_trans _ hb
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_union.mp ((s.correct _ _).mp hs i hi)).resolve_left hn

end Support

end Masking.FastCheck
