/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Security.Relations
public import Mathlib.Data.ENat.Lattice

/-!
# Vocabulary for lower bounds

A lower bound is a statement about all circuits that have a security property.
This file gives the definitions for such statements.

## Main definitions

* `Masking.minCost good cost`: the smallest cost of an object that satisfies `good`.
  The value is `⊤` if no object satisfies `good`.
* `Masking.IsProbingSecureImpl`, `Masking.IsNIImpl`, `Masking.IsSNIImpl`:
  a masked circuit implements a function and has a security property.
* `Masking.probingComplexity`, `Masking.niComplexity`, `Masking.sniComplexity`:
  the smallest cost of such a circuit.

A lower bound `b ≤ niComplexity …` is equivalent to `∀ c, IsNIImpl … c → b ≤ cost c`
(`Masking.le_minCost_iff`).
An upper bound comes from one circuit (`Masking.minCost_le`).

All three implementation predicates require `c.WellFormed`. They allow omitted and
repeated input sources. A minimum restricted to complete layouts needs the extra
condition `c.Complete` in the predicate passed to `minCost`. Completeness still allows
repeated sources.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

section MinCost

variable {α : Type*}

/-- The smallest cost of an object that satisfies `good`. -/
noncomputable def minCost (good : α → Prop) (cost : α → ℕ) : ℕ∞ :=
  ⨅ a, ⨅ _ : good a, (cost a : ℕ∞)

theorem le_minCost_iff {good : α → Prop} {cost : α → ℕ} {b : ℕ∞} :
    b ≤ minCost good cost ↔ ∀ a, good a → b ≤ cost a := by
  simp only [minCost, le_iInf_iff]

theorem minCost_le {good : α → Prop} {cost : α → ℕ} {a : α} (h : good a) :
    minCost good cost ≤ cost a := by
  exact (le_minCost_iff.mp le_rfl) a h

theorem minCost_eq_top_iff {good : α → Prop} {cost : α → ℕ} :
    minCost good cost = ⊤ ↔ ∀ a, ¬ good a := by
  rw [← top_le_iff, le_minCost_iff]
  simp [ENat.natCast_ne_top]

/-- Strengthening the property can only increase the minimum or leave it unchanged. -/
theorem minCost_mono {good good' : α → Prop} {cost : α → ℕ} (h : ∀ a, good a → good' a) :
    minCost good' cost ≤ minCost good cost := by
  exact le_minCost_iff.mpr fun a ha => minCost_le (h a ha)

theorem minCost_mono_cost {good : α → Prop} {cost cost' : α → ℕ}
    (h : ∀ a, good a → cost a ≤ cost' a) : minCost good cost ≤ minCost good cost' := by
  exact le_minCost_iff.mpr fun a ha => (minCost_le ha).trans (by exact_mod_cast h a ha)

/-- If an object satisfies `good`, then one such object has the smallest cost. -/
theorem exists_cost_eq_minCost {good : α → Prop} {cost : α → ℕ} (h : ∃ a, good a) :
    ∃ a, good a ∧ (cost a : ℕ∞) = minCost good cost := by
  classical
  obtain ⟨a, ha⟩ := h
  have hex : ∃ n, ∃ x, good x ∧ cost x = n := ⟨_, a, ha, rfl⟩
  obtain ⟨x, hx, heq⟩ := Nat.find_spec hex
  refine ⟨x, hx, le_antisymm (le_minCost_iff.mpr fun y hy => ?_) (minCost_le hx)⟩
  rw [heq]
  exact_mod_cast Nat.find_min' hex ⟨y, hy, rfl⟩

end MinCost

section Secure

variable {σ : Signature.{0}} {ι κ : Type*} {nI nO : ℕ} {V : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Inhabited V]

/-- Require valid outputs, implementation of `f` and probing security at order `t`.
The input layout may omit or repeat sources. -/
def IsProbingSecureImpl (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) (t : ℕ) (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  c.WellFormed ∧ Implements (c.toGadget I) encIn encOut f ∧
    IsProbingSecure (c.toGadget I) encIn t

/-- Require valid outputs, implementation of `f` and NI at order `t`.
The input layout may omit or repeat sources. -/
def IsNIImpl (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) (t : ℕ) (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  c.WellFormed ∧ Implements (c.toGadget I) encIn encOut f ∧ IsNI (c.toGadget I) t

/-- Require valid outputs, implementation of `f` and SNI at order `t`.
The input layout may omit or repeat sources. -/
def IsSNIImpl (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) (t : ℕ) (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  c.WellFormed ∧ Implements (c.toGadget I) encIn encOut f ∧ IsSNI (c.toGadget I) t

/-- The smallest cost of a `t`-probing secure circuit for `f`. -/
noncomputable def probingComplexity (I : Interpretation σ V) (encIn : Encoding nI V)
    (encOut : Encoding nO V) (f : (ι → V) → κ → V) (t : ℕ)
    (cost : MaskedCircuit σ ι κ nI nO → ℕ) : ℕ∞ :=
  minCost (IsProbingSecureImpl I encIn encOut f t) cost

/-- The smallest cost of a `t`-NI circuit for `f`. -/
noncomputable def niComplexity (I : Interpretation σ V) (encIn : Encoding nI V)
    (encOut : Encoding nO V) (f : (ι → V) → κ → V) (t : ℕ)
    (cost : MaskedCircuit σ ι κ nI nO → ℕ) : ℕ∞ :=
  minCost (IsNIImpl I encIn encOut f t) cost

/-- The smallest cost of a `t`-SNI circuit for `f`. -/
noncomputable def sniComplexity (I : Interpretation σ V) (encIn : Encoding nI V)
    (encOut : Encoding nO V) (f : (ι → V) → κ → V) (t : ℕ)
    (cost : MaskedCircuit σ ι κ nI nO → ℕ) : ℕ∞ :=
  minCost (IsSNIImpl I encIn encOut f t) cost

variable (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
  (f : (ι → V) → κ → V) (cost : MaskedCircuit σ ι κ nI nO → ℕ)

private theorem complexity_bounds (t : ℕ) :
    (encIn.IsPrivate t →
      probingComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t cost) ∧
    niComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t cost ∧
    (∀ c, IsSNIImpl I encIn encOut f t c → sniComplexity I encIn encOut f t cost ≤ cost c) := by
  refine ⟨fun henc => ?_, ?_, fun _ hc => minCost_le hc⟩
  · apply minCost_mono
    exact fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.isProbingSecure henc⟩
  · apply minCost_mono
    exact fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.isNI⟩

/-- The NI complexity is at most the SNI complexity. -/
theorem niComplexity_le_sniComplexity (t : ℕ) :
    niComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t cost := by
  exact (complexity_bounds I encIn encOut f cost t).2.1

/-- For a private encoding, the probing complexity is at most the NI complexity. -/
theorem probingComplexity_le_niComplexity (t : ℕ) (henc : encIn.IsPrivate t) :
    probingComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t cost := by
  exact (complexity_bounds I encIn encOut f cost t).1 henc

private theorem complexity_mono {t t' : ℕ} (h : t ≤ t') :
    niComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t' cost ∧
    sniComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t' cost ∧
    probingComplexity I encIn encOut f t cost ≤ probingComplexity I encIn encOut f t' cost := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply minCost_mono
    exact fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.mono h⟩

/-- The NI complexity does not decrease when the order increases. -/
theorem niComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    niComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t' cost := by
  exact (complexity_mono I encIn encOut f cost h).1

/-- The SNI complexity does not decrease when the order increases. -/
theorem sniComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    sniComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t' cost := by
  exact (complexity_mono I encIn encOut f cost h).2.1

/-- The probing complexity does not decrease when the order increases. -/
theorem probingComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    probingComplexity I encIn encOut f t cost ≤ probingComplexity I encIn encOut f t' cost := by
  exact (complexity_mono I encIn encOut f cost h).2.2

/-- An SNI circuit gives an upper bound for the SNI complexity. -/
theorem sniComplexity_le {t : ℕ} {c : MaskedCircuit σ ι κ nI nO}
    (h : IsSNIImpl I encIn encOut f t c) : sniComplexity I encIn encOut f t cost ≤ cost c := by
  exact (complexity_bounds I encIn encOut f cost t).2.2 c h

end Secure

end Masking
