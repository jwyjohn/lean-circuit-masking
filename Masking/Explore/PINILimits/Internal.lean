/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# Internal probes and the size of the random space

The lower bounds of `Masking.Explore.PINILimits.RandomSpace` use probes on output shares only. Can
probes on internal wires give a larger lower bound on the size of the random space of a gadget?

The answer is no, for each number of shares and each order. Remove all internal wires of a gadget and
keep the output shares as the only wires. The outputs and the random space do not change. If the
gadget was `t`-PINI, the new gadget is `t`-PINI. The same holds for `t`-SNI. Thus the least random
space of the correct `t`-PINI gadgets for a given function is the least random space of such gadgets
with output wires only.

This statement is about the abstract model `Masking.Gadget`, where an output share can be each
function of the inputs and of the random value. A circuit over a fixed gate basis must compute its
output shares with gates, and each gate is a wire. For the number of random words of a circuit,
internal probes can make a difference. This question is open; see the report.

## Main statements

* `Masking.PINILimits.isPINI_outputGadget`, `Masking.PINILimits.isSNI_outputGadget`
* `Masking.PINILimits.exists_outputGadget_of_isPINI`
-/

@[expose] public section

namespace Masking

namespace PINILimits

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

/-- The gadget with the same outputs and the same random space, and with the output shares as the
only wires. -/
def outputGadget (G : Gadget ι κ nI nO V R W) : Gadget ι κ nI nO V R (κ × Fin nO) where
  wire w x r := G.wire (G.out w.1 w.2) x r
  out l j := (l, j)

/-- The outputs do not change. -/
theorem outputGadget_output (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (r : R) :
    (outputGadget G).output x r = G.output x r :=
  rfl

/-- Correctness does not change. -/
theorem implements_outputGadget_iff (G : Gadget ι κ nI nO V R W) (encI : Encoding nI V)
    (encO : Encoding nO V) (f : (ι → V) → κ → V) :
    Implements (outputGadget G) encI encO f ↔ Implements G encI encO f :=
  Iff.rfl

variable [Fintype R] [DecidableEq V] [DecidableEq W] [DecidableEq κ]

/-- A `t`-PINI gadget stays `t`-PINI when the output shares are its only wires. -/
theorem isPINI_outputGadget [Fintype κ] {G : Gadget ι κ n n V R W} {t : ℕ} (h : IsPINI G t) :
    IsPINI (outputGadget G) t := by
  intro P A hPA
  let φ : κ × Fin n → W := fun w => G.out w.1 w.2
  have hc : (P.image φ).card + A.card ≤ t := by
    have hi := Finset.card_image_le (s := P) (f := φ)
    omega
  obtain ⟨B, hB, hs⟩ := h (P.image φ) A hc
  refine ⟨B, hB.trans Finset.card_image_le, ?_⟩
  have mem (w : κ × Fin n) (hw : w ∈ P ∪ (outputGadget G).outWiresAt A) :
      φ w ∈ P.image φ ∪ G.outWiresAt A := by
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ hw)
    · refine Finset.mem_union_right _ ?_
      unfold Gadget.outWiresAt Gadget.outWires at hw ⊢
      obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hw
      subst hpw
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hs' := hs.comp fun o (w : ↥(P ∪ (outputGadget G).outWiresAt A)) => o ⟨φ w.1, mem w.1 w.2⟩
  exact hs'

/-- A `t`-SNI gadget stays `t`-SNI when the output shares are its only wires. -/
theorem isSNI_outputGadget {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t) :
    IsSNI (outputGadget G) t := by
  intro P O hPO
  let φ : κ × Fin nO → W := fun w => G.out w.1 w.2
  have hc : (P.image φ).card + O.card ≤ t := by
    have hi := Finset.card_image_le (s := P) (f := φ)
    omega
  obtain ⟨S, hS, hs⟩ := h (P.image φ) O hc
  refine ⟨S, fun i => (hS i).trans Finset.card_image_le, ?_⟩
  have mem (w : κ × Fin nO) (hw : w ∈ P ∪ (outputGadget G).outWires O) :
      φ w ∈ P.image φ ∪ G.outWires O := by
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ hw)
    · refine Finset.mem_union_right _ ?_
      unfold Gadget.outWires at hw ⊢
      obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hw
      subst hpw
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hs' := hs.comp fun o (w : ↥(P ∪ (outputGadget G).outWires O)) => o ⟨φ w.1, mem w.1 w.2⟩
  exact hs'

/-- For each correct `t`-PINI gadget there is a correct `t`-PINI gadget with the same random space and
the same outputs whose only wires are the output shares. Thus a lower bound on the size of the random
space that holds for the gadgets with output wires only holds for all gadgets, and internal probes
cannot make such a bound larger. -/
theorem exists_outputGadget_of_isPINI [Fintype κ] {G : Gadget ι κ n n V R W}
    {encI encO : Encoding n V} {f : (ι → V) → κ → V} {t : ℕ} (hG : Implements G encI encO f)
    (h : IsPINI G t) :
    ∃ G' : Gadget ι κ n n V R (κ × Fin n),
      Implements G' encI encO f ∧ IsPINI G' t ∧ ∀ x r, G'.output x r = G.output x r :=
  ⟨outputGadget G, hG, isPINI_outputGadget h, fun _ _ => rfl⟩

end PINILimits

end Masking
