/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# Composition theorems

This file states how the security notions behave under composition.

## Main statements

Sequential composition through one sharing (the type `κ` of the middle sharings has one
element):

* `Masking.IsNI.comp`: non-interference is closed under sequential composition.
* `Masking.IsSNI.comp_isNI`: an SNI gadget after an NI gadget gives an SNI gadget.
* `Masking.IsSNI.comp`: strong non-interference is closed under sequential composition.

Fan-out:

* `Masking.IsNI.comp_refresh`: a two-input NI gadget on `x` and on an SNI refresh of `x` is NI.
  Without the refresh the statement is false in general.

Probe-isolating non-interference is closed under each composition:

* `Masking.IsPINI.comp`: sequential composition through any number of sharings.
* `Masking.IsPINI.par`: parallel composition.
* `Masking.IsPINI.mapInputs`: fan-out.

## References

* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {nI nM nO n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
variable [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]

/-! ### Sequential composition through one sharing -/

/-- Non-interference is closed under sequential composition through one sharing. -/
theorem IsNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsNI G₁ t) : IsNI (G₂.comp G₁) t := by
  sorry

/-- An SNI gadget after an NI gadget gives an SNI gadget. -/
theorem IsSNI.comp_isNI [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsNI G₁ t) :
    IsSNI (G₂.comp G₁) t := by
  sorry

/-- Strong non-interference is closed under sequential composition through one sharing. -/
theorem IsSNI.comp [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    {t : ℕ} (h₂ : IsSNI G₂ t) (h₁ : IsSNI G₁ t) : IsSNI (G₂.comp G₁) t := by
  sorry

/-- In the composition of an NI gadget after an SNI gadget, the simulation uses the probes on
the first gadget only. -/
theorem IsNI.comp_isSNI_tight [Unique κ] {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {t : ℕ} (h₂ : IsNI G₂ t) (h₁ : IsSNI G₁ t)
    (P₁ : Finset W₁) (P₂ : Finset W₂) (hP : P₁.card + P₂.card ≤ t) :
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P₁.card) ∧
      Simulatable ((G₂.comp G₁).obs (P₁.disjSum P₂)) S := by
  sorry

/-! ### Parallel composition -/

section Par

variable {ι₁ ι₂ κ₁ κ₂ : Type*}

/-- Non-interference is closed under parallel composition. -/
theorem IsNI.par {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {t : ℕ}
    (h₁ : IsNI G₁ t) (h₂ : IsNI G₂ t) : IsNI (G₁.par G₂) t := by
  sorry

/-- Strong non-interference is closed under parallel composition. -/
theorem IsSNI.par {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {t : ℕ}
    (h₁ : IsSNI G₁ t) (h₂ : IsSNI G₂ t) : IsSNI (G₁.par G₂) t := by
  sorry

/-- Probe-isolating non-interference is closed under parallel composition. -/
theorem IsPINI.par [Fintype κ₁] [Fintype κ₂] {G₁ : Gadget ι₁ κ₁ n n V R₁ W₁}
    {G₂ : Gadget ι₂ κ₂ n n V R₂ W₂} {t : ℕ} (h₁ : IsPINI G₁ t) (h₂ : IsPINI G₂ t) :
    IsPINI (G₁.par G₂) t := by
  sorry

end Par

/-! ### Fan-out -/

/-- Refresh before reuse: a two-input NI gadget on `x` and on an SNI refresh of `x` is NI. -/
theorem IsNI.comp_refresh
    {G : Gadget (Unit ⊕ Unit) κ n nO V R₂ W₂} {Rf : Gadget Unit Unit n n V R₁ W₁} {t : ℕ}
    (hG : IsNI G t) (hRf : IsSNI Rf t) :
    IsNI ((G.comp ((Gadget.wiring Unit n V).par Rf)).mapInputs fun _ => ()) t := by
  sorry

/-- Probe-isolating non-interference is closed under fan-out. -/
theorem IsPINI.mapInputs {ι' : Type*} [Fintype κ] {G : Gadget ι κ n n V R₁ W₁} {t : ℕ}
    (h : IsPINI G t) (f : ι → ι') : IsPINI (G.mapInputs f) t := by
  sorry

/-- A selection of the outputs keeps probe-isolating non-interference. -/
theorem IsPINI.comapOutputs {κ' : Type*} [Fintype κ] [Fintype κ'] {G : Gadget ι κ n n V R₁ W₁}
    {t : ℕ} (h : IsPINI G t) (f : κ' → κ) : IsPINI (G.comapOutputs f) t := by
  sorry

/-! ### Probe-isolating non-interference -/

/-- Probe-isolating non-interference is closed under sequential composition through any number
of sharings. -/
theorem IsPINI.comp [Fintype κ] [Fintype μ] {G₂ : Gadget κ μ n n V R₂ W₂}
    {G₁ : Gadget ι κ n n V R₁ W₁} {t : ℕ} (h₂ : IsPINI G₂ t) (h₁ : IsPINI G₁ t) :
    IsPINI (G₂.comp G₁) t := by
  sorry

end Masking
