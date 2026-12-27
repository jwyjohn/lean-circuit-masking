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
  sorry

theorem minCost_le {good : α → Prop} {cost : α → ℕ} {a : α} (h : good a) :
    minCost good cost ≤ cost a := by
  sorry

theorem minCost_eq_top_iff {good : α → Prop} {cost : α → ℕ} :
    minCost good cost = ⊤ ↔ ∀ a, ¬ good a := by
  sorry

/-- A stronger property has a larger smallest cost. -/
theorem minCost_mono {good good' : α → Prop} {cost : α → ℕ} (h : ∀ a, good a → good' a) :
    minCost good' cost ≤ minCost good cost := by
  sorry

theorem minCost_mono_cost {good : α → Prop} {cost cost' : α → ℕ}
    (h : ∀ a, good a → cost a ≤ cost' a) : minCost good cost ≤ minCost good cost' := by
  sorry

/-- If an object satisfies `good`, then one such object has the smallest cost. -/
theorem exists_cost_eq_minCost {good : α → Prop} {cost : α → ℕ} (h : ∃ a, good a) :
    ∃ a, good a ∧ (cost a : ℕ∞) = minCost good cost := by
  sorry

end MinCost

section Secure

variable {σ : Signature.{0}} {ι κ : Type*} {nI nO : ℕ} {V : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Inhabited V]

/-- The circuit `c` is well-formed, implements `f`, and is `t`-probing secure. -/
def IsProbingSecureImpl (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) (t : ℕ) (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  c.WellFormed ∧ Implements (c.toGadget I) encIn encOut f ∧
    IsProbingSecure (c.toGadget I) encIn t

/-- The circuit `c` is well-formed, implements `f`, and is `t`-NI. -/
def IsNIImpl (I : Interpretation σ V) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) (t : ℕ) (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  c.WellFormed ∧ Implements (c.toGadget I) encIn encOut f ∧ IsNI (c.toGadget I) t

/-- The circuit `c` is well-formed, implements `f`, and is `t`-SNI. -/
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

/-- The NI complexity is at most the SNI complexity. -/
theorem niComplexity_le_sniComplexity (t : ℕ) :
    niComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t cost := by
  sorry

/-- For a private encoding, the probing complexity is at most the NI complexity. -/
theorem probingComplexity_le_niComplexity (t : ℕ) (henc : encIn.IsPrivate t) :
    probingComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t cost := by
  sorry

/-- The NI complexity does not decrease when the order increases. -/
theorem niComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    niComplexity I encIn encOut f t cost ≤ niComplexity I encIn encOut f t' cost := by
  sorry

/-- The SNI complexity does not decrease when the order increases. -/
theorem sniComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    sniComplexity I encIn encOut f t cost ≤ sniComplexity I encIn encOut f t' cost := by
  sorry

/-- The probing complexity does not decrease when the order increases. -/
theorem probingComplexity_mono {t t' : ℕ} (h : t ≤ t') :
    probingComplexity I encIn encOut f t cost ≤ probingComplexity I encIn encOut f t' cost := by
  sorry

/-- An SNI circuit gives an upper bound for the SNI complexity. -/
theorem sniComplexity_le {t : ℕ} {c : MaskedCircuit σ ι κ nI nO}
    (h : IsSNIImpl I encIn encOut f t c) : sniComplexity I encIn encOut f t cost ≤ cost c := by
  sorry

end Secure

end Masking
