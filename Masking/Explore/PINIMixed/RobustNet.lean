/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Registers
public import Masking.Explore.PINIMixed.Arx

/-!
# Glitch propagation through a network with shared intermediate results

Appending a cell retains all old sharings. Each input of the cell selects a sharing
of the preceding network. Extended probes follow marked input wires to their
selected outputs. Several inputs may select the same sharing.
-/

@[expose] public section

namespace Masking.PINIMixed

/-- Append a glitch-robust cell, retaining all earlier outputs for later use. -/
theorem robustAppend {ι κ α β : Type*} {n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
    [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    [Fintype κ] [Fintype β] {G₁ : Gadget ι κ n n V R₁ W₁} {G₂ : Gadget α β n n V R₂ W₂}
    {ext₁ : W₁ → Finset W₁} {ext₂ : W₂ → Finset W₂} {src : W₂ → Option (α × Fin n)}
    {t : ℕ} (h₁ : IsRobustPINI G₁ ext₁ t) (h₂ : IsRobustPINI G₂ ext₂ t)
    (he : G₁.IsExtension ext₁) (hs : G₂.IsInputMap src) (f : α → κ) :
    IsRobustPINI (G₁.append G₂ f)
      (compExt G₁ ext₁ ext₂ fun w => (src w).map (Prod.map f id)) t := by
  intro P A hP
  have hc := Finset.card_toLeft_add_card_toRight (u := P)
  obtain ⟨B₂,hB₂,s₂⟩ := h₂.mapInputs f P.toRight A (by omega)
  have hu := Finset.card_union_le A B₂
  obtain ⟨B₁,hB₁,s₁⟩ := h₁ P.toLeft (A ∪ B₂) (by omega)
  have hb := Finset.card_union_le B₁ B₂
  refine ⟨B₁ ∪ B₂, by omega, (Simulatable.comp_ext he (hs.mapInputs f) s₁ s₂
    (P := P ∪ (G₁.append G₂ f).outWiresAt A) ?_ ?_).mono ?_⟩
  · intro i j hj
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (a := (i,j)) _
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩))
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases w with w | w
      · exact Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toLeft.mpr hw))
      · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toRight.mpr hw))
    · obtain ⟨⟨i | i,j⟩,hj,rfl⟩ := Finset.mem_image.mp hw
      · refine Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ ?_)
        exact Finset.mem_image_of_mem (a := (i,j)) _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_product.mp hj).2⟩)
      · refine Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ ?_)
        exact Finset.mem_image_of_mem (a := (i,j)) _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, (Finset.mem_product.mp hj).2⟩)
  · intro _ j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto

variable {n k : ℕ} {ι κ : Type}

/-- Glitch information for one typed cell. Only marked inputs extend into earlier cells. -/
structure RCell (C : MCell n k) where
  /-- Local extension of each probe. -/
  ext : C.cell.Wire → Finset C.cell.Wire
  /-- Input shares that can transmit glitches. -/
  src : C.cell.Wire → Option (C.cell.In × Fin n)
  /-- Declared register count of the cell. -/
  regs : ℕ
  /-- Each extended probe determines the wire value. -/
  isExt : C.cell.gadget.IsExtension ext
  /-- Each input mark selects the specified share. -/
  isSrc : C.cell.gadget.IsInputMap src
  /-- Security for each order. -/
  secure : ∀ t, IsRobustPINI C.cell.gadget ext t

/-- The network extension and a declared register count. -/
structure RNet [DecidableEq ι] [Fintype κ] (N : MNet n k ι κ) where
  /-- Extension of a probe in the network. -/
  ext : N.toNetwork.Wire → Finset N.toNetwork.Wire
  /-- `RNet.nil` starts at zero and `RNet.snoc` adds the next cell's count. -/
  regs : ℕ
  /-- Each extended probe determines the wire value. -/
  isExt : N.toNetwork.toGadget.IsExtension ext
  /-- Security of all sharings before output selection. -/
  secure : ∀ t, IsRobustPINI N.toNetwork.toGadget ext t

/-- An empty network contains only its input wires. -/
def RNet.nil [DecidableEq ι] [Fintype ι] : RNet (MNet.nil (n := n) (k := k) (ι := ι)) :=
  ⟨fun w => {w}, 0, Gadget.isExtension_of_mem fun _ => Finset.mem_singleton_self _,
    fun t => isRobustPINI_singleton_iff.mpr (isPINI_wiring t)⟩

/-- Add a cell and connect all its marked inputs to the preceding network. -/
def RNet.snoc [DecidableEq ι] [Fintype κ] {N : MNet n k ι κ} (s : RNet N)
    {C : MCell n k} (c : RCell C) (f : C.cell.In → κ) : RNet (N.snoc C f) :=
  ⟨compExt N.toNetwork.toGadget s.ext c.ext (fun w => (c.src w).map (Prod.map f id)),
    s.regs + c.regs, Gadget.IsExtension.comp (c.isExt.mapInputs f) s.isExt (c.isSrc.mapInputs f),
    fun t => robustAppend (s.secure t) (c.secure t) s.isExt c.isSrc f⟩

/-- A combinational word circuit has no registers. All its share inputs propagate glitches. -/
def RCell.word {a b : ℕ} (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
    (h : ∀ t, IsRobustPINI (c.toGadget (wordInterp k)) c.combinational.glitchExt t)
    (dIn : Fin a → Dom) (dOut : Fin b → Dom) (fn : (Fin a → BitVec k) → Fin b → BitVec k) :
    RCell (.ofCircuit c dIn dOut fn) :=
  ⟨c.combinational.glitchExt, c.combinational.inputSrc, 0,
    c.combinational.isExtension_glitchExt _, c.combinational.isInputMap_inputSrc _, h⟩

/-- Convert a circuit with explicit register gates to a typed conversion cell. -/
abbrev Conv.ofReg (c : RegConversion k) : Conv 2 k :=
  ⟨Fin c.randCount → BitVec k, Option (Cslib.Circuits.Wire c.inputCount c.size),
    c.toGadget (regInterp (wordInterp k)), c.size, c.randCount⟩

/-- Each word on the tape ranges independently over all bit vectors. -/
theorem Conv.ofReg_randOk (c : RegConversion k) : (Conv.ofReg c).RandOk := by
  change Fintype.card (Fin c.randCount → BitVec k) = _
  rw [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

/-- Use the actual registers and input wires of a conversion circuit. -/
def RCell.conv (c : RegConversion k)
    (h : ∀ t, IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t)
    (di do' : Dom) : RCell ((Conv.ofReg c).cell di do') :=
  ⟨c.glitchExt, c.inputSrc, c.regCount, c.isExtension_glitchExt _, c.isInputMap_inputSrc _, h⟩

end Masking.PINIMixed
