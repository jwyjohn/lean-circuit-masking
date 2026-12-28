/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# Security notions in the robust probing model

In the robust probing model, one probe observes a finite set of wires.
An extension map `ext : W → Finset W` gives the set of wires that a probe on `w` observes.
A probe set `P` observes the wires in `P.biUnion ext`, but it counts as `|P|` probes.
The definitions have no condition on the map `ext`: the set `ext w` can have one wire, and it can
be empty.

Each robust notion is the standard notion of `Masking.Security.Notions` with this change only.
The file `Masking.Robust.Circuit` gives the extension map for glitches.
The file `Masking.Robust.Transition` gives the extension map for transitions.

## Main definitions

* `Masking.IsRobustProbingSecure G ext enc t`: robust `t`-probing security.
* `Masking.IsRobustNI G ext t`: robust `t`-non-interference.
* `Masking.IsRobustSNI G ext t`: robust `t`-strong non-interference.
* `Masking.IsRobustPINI G ext t`: robust `t`-probe-isolating non-interference.
* `Masking.Gadget.Determines G Q P`: the values on the wires in `Q` determine the values on the
  wires in `P`.
* `Masking.Gadget.IsExtension G ext`: the extended probe of each wire determines the value of
  this wire.

## Implementation notes

The extended probe of a wire does not always contain the wire. A glitch-extended probe on the
output of a combinational gate gives the stable signals at the start of the combinational logic.
These signals determine the value of the wire. Thus the condition `w ∈ ext w` is too strong for
glitches, and `Gadget.IsExtension` is the correct condition.

In `IsRobustSNI` and `IsRobustPINI`, the probes on the output shares are extended also.
This agrees with Definition 5 of Müller and Moradi.

The notions quantify over the stable values of the input shares, and the extension map stays inside
the gadget. Thus they do not include glitches that come from outside the gadget. This agrees with
Definition 16 of Cassiers and Standaert. The notions have no rule for the extended probe on an
input wire. For the glitch map of a circuit, `Masking.RegisterCircuit.glitchExt_input` proves that
this probe observes the input wire only. The composition theorem in `Masking.Robust.Composition`
includes the glitches that go from one gadget to the next gadget through the marked input wires.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Definitions 11 to 16.
* N. Müller, A. Moradi, *Robust but Relaxed Probing Model*, TCHES 2024 (4), Definitions 3 to 5.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

/-! ### The notions -/

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Robust `t`-probing security for the input encoding `enc` and the extension map `ext`. -/
def IsRobustProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (ext : W → Finset W) (enc : Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).1) p.2)

/-- Robust `t`-non-interference for the extension map `ext`. -/
def IsRobustNI (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P.biUnion ext)) S

/-- Robust `t`-strong non-interference for the extension map `ext`. -/
def IsRobustSNI (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs ((P ∪ G.outWires O).biUnion ext)) S

/-- Robust `t`-probe-isolating non-interference for the extension map `ext`. -/
def IsRobustPINI [Fintype κ] (G : Gadget ι κ n n V R W) (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ B : Finset (Fin n),
      B.card ≤ P.card ∧
        Simulatable (G.obs ((P ∪ G.outWiresAt A).biUnion ext)) (fun _ => A ∪ B)

/-! ### Decidability -/

instance IsRobustProbingSecure.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (enc : Encoding nI V) (t : ℕ) :
    Decidable (IsRobustProbingSecure G ext enc t) := by
  unfold IsRobustProbingSecure
  infer_instance

instance IsRobustNI.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) :
    Decidable (IsRobustNI G ext t) := by
  unfold IsRobustNI
  infer_instance

instance IsRobustSNI.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] [Fintype W] (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (t : ℕ) :
    Decidable (IsRobustSNI G ext t) := by
  unfold IsRobustSNI
  infer_instance

instance IsRobustPINI.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V] [Fintype W]
    (G : Gadget ι κ n n V R W) (ext : W → Finset W) (t : ℕ) :
    Decidable (IsRobustPINI G ext t) := by
  unfold IsRobustPINI
  infer_instance

end

/-! ### Sets of wires that determine other wires -/

namespace Gadget

/-- The values on the wires in `Q` determine the values on the wires in `P`. -/
def Determines (G : Gadget ι κ nI nO V R W) (Q P : Finset W) : Prop :=
  ∀ x x' r r', (∀ w ∈ Q, G.wire w x r = G.wire w x' r') →
    ∀ w ∈ P, G.wire w x r = G.wire w x' r'

instance Determines.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] (G : Gadget ι κ nI nO V R W) (Q P : Finset W) :
    Decidable (G.Determines Q P) := by
  unfold Determines
  infer_instance

/-- The extended probe of each wire determines the value of this wire. -/
def IsExtension (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) : Prop :=
  ∀ w, G.Determines (ext w) {w}

instance IsExtension.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype W] (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) :
    Decidable (G.IsExtension ext) := by
  unfold IsExtension
  infer_instance

variable {G : Gadget ι κ nI nO V R W}

/-- A set of wires determines each of its subsets. -/
theorem Determines.of_subset {Q P : Finset W} (h : P ⊆ Q) : G.Determines Q P :=
  fun _ _ _ _ hq w hw => hq w (h hw)

theorem Determines.trans {Q P T : Finset W} (h : G.Determines Q P) (h' : G.Determines P T) :
    G.Determines Q T :=
  fun x x' r r' hq => h' x x' r r' (h x x' r r' hq)

theorem Determines.union [DecidableEq W] {Q P T : Finset W} (h : G.Determines Q P)
    (h' : G.Determines Q T) : G.Determines Q (P ∪ T) :=
  fun x x' r r' hq w hw => (Finset.mem_union.mp hw).elim (h x x' r r' hq w) (h' x x' r r' hq w)

/-- If each extended probe for `ext` determines the extended probe for `ext'`, the same is true
for sets of probes. -/
theorem Determines.biUnion [DecidableEq W] {ext ext' : W → Finset W}
    (h : ∀ w, G.Determines (ext w) (ext' w)) (P : Finset W) :
    G.Determines (P.biUnion ext) (P.biUnion ext') := by
  intro x x' r r' hq v hv
  obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
  exact h w x x' r r' (fun u hu => hq u (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩)) v hv

/-- A probe that observes its own wire is an extension. -/
theorem isExtension_of_mem {ext : W → Finset W} (h : ∀ w, w ∈ ext w) : G.IsExtension ext :=
  fun w => Determines.of_subset (Finset.singleton_subset_iff.mpr (h w))

/-- The extended probes on a set of wires determine the values of these wires. -/
theorem IsExtension.determines [DecidableEq W] {ext : W → Finset W} (h : G.IsExtension ext)
    (P : Finset W) : G.Determines (P.biUnion ext) P := by
  have e := Determines.biUnion h P
  rwa [show P.biUnion (fun w => ({w} : Finset W)) = P from Finset.biUnion_singleton_eq_self] at e

end Gadget

/-! ### Transfer of distributions -/

/-- If the wires in `Q` determine the wires in `P`, a simulation of `Q` gives a simulation
of `P`. -/
theorem Simulatable.of_determines [Fintype R] [DecidableEq V] [DecidableEq W]
    {G : Gadget ι κ nI nO V R W} {Q P : Finset W} {S : ι → Finset (Fin nI)}
    (hs : Simulatable (G.obs Q) S) (h : G.Determines Q P) : Simulatable (G.obs P) S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
  refine sameDist_of_equiv e fun r => funext fun w => ?_
  exact h x' x (e r) r (fun v hv => congrFun (he r) ⟨v, hv⟩) w.1 w.2

/-- If the wires in `Q` determine the wires in `P`, equal distributions on `Q` give equal
distributions on `P`. The two sample spaces can be different. -/
theorem SameDist.of_determines {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype V]
    [DecidableEq V] [DecidableEq W] {G : Gadget ι κ nI nO V R W} {Q P : Finset W}
    {f : Ω₁ → (ι → Fin nI → V) × R} {g : Ω₂ → (ι → Fin nI → V) × R}
    (hs : SameDist (fun p => G.obs Q (f p).1 (f p).2) (fun p => G.obs Q (g p).1 (g p).2))
    (h : G.Determines Q P) :
    SameDist (fun p => G.obs P (f p).1 (f p).2) (fun p => G.obs P (g p).1 (g p).2) := by
  classical
  cases isEmpty_or_nonempty (P → V) with
  | inl hP => exact fun v => isEmptyElim v
  | inr hP =>
    let φ : (Q → V) → P → V := fun q =>
      if hq : ∃ z : (ι → Fin nI → V) × R, G.obs Q z.1 z.2 = q then
        G.obs P hq.choose.1 hq.choose.2 else Classical.choice hP
    have hφ (z : (ι → Fin nI → V) × R) : φ (G.obs Q z.1 z.2) = G.obs P z.1 z.2 := by
      have hz : ∃ z' : (ι → Fin nI → V) × R, G.obs Q z'.1 z'.2 = G.obs Q z.1 z.2 := ⟨z, rfl⟩
      simp only [φ, hz, ↓reduceDIte]
      funext w
      exact h _ _ _ _ (fun v hv => congrFun hz.choose_spec ⟨v, hv⟩) w.1 w.2
    have hc := hs.comp φ
    rwa [show φ ∘ (fun p => G.obs Q (f p).1 (f p).2) = fun p => G.obs P (f p).1 (f p).2 from
        funext fun p => hφ (f p),
      show φ ∘ (fun p => G.obs Q (g p).1 (g p).2) = fun p => G.obs P (g p).1 (g p).2 from
        funext fun p => hφ (g p)] at hc

end Masking
