/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Relations

/-!
# Transition-extended probes

A transition leaks the values of one circuit wire in two consecutive clock cycles. In the circuit
execution of a sequential circuit, each circuit wire has one wire for each cycle. The map `prev`
gives the wire of the previous cycle, if it exists. A transition-extended probe on a wire observes
the wire and its previous wire.

For glitches and transitions together, the source applies the transitions first, and then it
applies the glitches to each wire of the pair.

This file contains the definitions and their basic relations only. It contains no theorem about a
concrete sequential gadget. The caller supplies the map `prev`. For the composition of gadgets
with transitions, the source uses a stronger notion, O-PINI. This file does not define O-PINI, and
it does not prove that a stronger notion is necessary.

## Main definitions

* `Masking.transitionExt prev`: the extension map for transitions.
* `Masking.transitionGlitchExt prev ext`: the extension map for transitions and for a second
  extension map, for example the map for glitches.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Section 4.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*} [DecidableEq W]

/-- The transition-extended probe of a wire: the wire and the same circuit wire in the previous
cycle. -/
def transitionExt (prev : W → Option W) (w : W) : Finset W := insert w (prev w).toFinset

/-- The extended probe for transitions and for the extension map `ext`. Each wire of the
transition is extended with `ext`. -/
def transitionGlitchExt (prev : W → Option W) (ext : W → Finset W) (w : W) : Finset W :=
  (transitionExt prev w).biUnion ext

theorem mem_transitionExt {prev : W → Option W} {w v : W} :
    v ∈ transitionExt prev w ↔ v = w ∨ prev w = some v := by
  simp [transitionExt, Option.mem_def]

/-- Without previous wires, a transition-extended probe is a standard probe. -/
theorem transitionExt_none (w : W) : transitionExt (fun _ => none) w = {w} := by
  simp [transitionExt]

/-- Without previous wires, the combined extension map is the map `ext`. -/
theorem transitionGlitchExt_none (ext : W → Finset W) (w : W) :
    transitionGlitchExt (fun _ => none) ext w = ext w := by
  rw [transitionGlitchExt, transitionExt_none, Finset.singleton_biUnion]

/-- Without glitches, the combined extension map is the map for transitions. -/
theorem transitionGlitchExt_singleton (prev : W → Option W) (w : W) :
    transitionGlitchExt prev (fun w => {w}) w = transitionExt prev w :=
  Finset.biUnion_singleton_eq_self

/-- The combined extended probe contains the extended probe for `ext`. -/
theorem subset_transitionGlitchExt (prev : W → Option W) (ext : W → Finset W) (w : W) :
    ext w ⊆ transitionGlitchExt prev ext w :=
  Finset.subset_biUnion_of_mem ext (mem_transitionExt.mpr (.inl rfl))

/-- A transition-extended probe determines the value of its wire. -/
theorem isExtension_transitionExt (G : Gadget ι κ nI nO V R W)
    (prev : W → Option W) : G.IsExtension (transitionExt prev) :=
  Gadget.isExtension_of_mem fun _ => mem_transitionExt.mpr (.inl rfl)

/-- If `ext` is an extension, the combined extended probe determines the transition-extended
probe. -/
theorem Gadget.IsExtension.determines_transitionExt {G : Gadget ι κ nI nO V R W}
    {ext : W → Finset W} (h : G.IsExtension ext) (prev : W → Option W) (w : W) :
    G.Determines (transitionGlitchExt prev ext w) (transitionExt prev w) :=
  h.determines _

/-- If `ext` is an extension, the combined extended probe determines the value of its wire. The
condition on `ext` cannot be omitted: for `ext = fun _ => ∅` the combined probe observes nothing.
The glitch map of a circuit obeys the condition
(`Masking.RegisterCircuit.isExtension_glitchExt`). -/
theorem Gadget.IsExtension.transitionGlitchExt {G : Gadget ι κ nI nO V R W}
    {ext : W → Finset W} (h : G.IsExtension ext) (prev : W → Option W) :
    G.IsExtension (transitionGlitchExt prev ext) :=
  fun w => (h.determines_transitionExt prev w).trans (isExtension_transitionExt G prev w)

variable [Fintype R] [DecidableEq V]

/-- Robust PINI for transitions and glitches gives robust PINI for glitches. This statement has no
condition on `ext`, because the combined extended probe contains the extended probe for `ext`. -/
theorem IsRobustPINI.of_transitionGlitchExt [Fintype κ] {G : Gadget ι κ n n V R W}
    {prev : W → Option W} {ext : W → Finset W} {t : ℕ}
    (h : IsRobustPINI G (transitionGlitchExt prev ext) t) : IsRobustPINI G ext t :=
  h.mono_ext (subset_transitionGlitchExt prev ext)

/-- Robust PINI for transitions and glitches gives robust PINI for transitions, if `ext` is an
extension. The condition on `ext` cannot be omitted: for `ext = fun _ => ∅` the hypothesis `h` is
true for each gadget. -/
theorem IsRobustPINI.transitionExt [Fintype κ] {G : Gadget ι κ n n V R W}
    {prev : W → Option W} {ext : W → Finset W} {t : ℕ}
    (h : IsRobustPINI G (transitionGlitchExt prev ext) t) (hext : G.IsExtension ext) :
    IsRobustPINI G (transitionExt prev) t :=
  h.of_determines (hext.determines_transitionExt prev)

/-- Robust probing security for transitions and glitches gives robust probing security for
glitches. -/
theorem IsRobustProbingSecure.of_transitionGlitchExt [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {prev : W → Option W}
    {ext : W → Finset W} {t : ℕ}
    (h : IsRobustProbingSecure G (transitionGlitchExt prev ext) enc t) :
    IsRobustProbingSecure G ext enc t :=
  h.mono_ext (subset_transitionGlitchExt prev ext)

end Masking
