/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredA2B
public import Masking.Explore.PINIMixed.RobustNet
public import Masking.Explore.PINIMixed.Adder

/-!
# The two-share adder with explicit register operations

Two independent copies of the registered Boolean to arithmetic conversion feed
a combinational share-wise addition. The registered arithmetic to Boolean
conversion takes the result. Extended probes cross both cell boundaries.
-/

@[expose] public section

namespace Masking.PINIMixed

/-- The two-share adder on Boolean sharings, with explicit registers in its conversions. -/
abbrev registeredAdder (k : ℕ) :=
  robustAdder (Conv.ofReg (robustB2A k)).gadget ((addGadget 2 k).toGadget (wordInterp k))
    (Conv.ofReg (robustA2B k)).gadget

/-- Glitch cones of the adder, including the two interfaces between stages. -/
def registeredAdderExt (k : ℕ) :=
  robustAdderExt (Conv.ofReg (robustB2A k)).gadget ((addGadget 2 k).toGadget (wordInterp k))
    (robustB2A k).glitchExt (addGadget 2 k).combinational.glitchExt (robustA2B k).glitchExt
    (addGadget 2 k).combinational.inputSrc (robustA2B k).inputSrc

/-- The output shares decode to the sum for every tape. -/
theorem registeredAdder_implements (k : ℕ) :
    Implements (registeredAdder k) (xorEncoding 2 k) (xorEncoding 2 k)
      fun s _ => s (.inl 0) + s (.inr 0) :=
  robustAdder_implements (robustB2A_implements k) (addGadget_implements 2 k)
    (robustA2B_implements k)

/-- Glitch-robust PINI of the adder, including intermediate probes. -/
theorem registeredAdder_isRobustPINI (k t : ℕ) :
    IsRobustPINI (registeredAdder k) (registeredAdderExt k) t :=
  robustAdder_isRobustPINI (robustB2A_isRobustPINI k t)
    (addGadget_isRobustPINI 2 k t (fun _ => false)) (robustA2B_isRobustPINI k t)
    ((robustB2A k).isExtension_glitchExt _) ((addGadget 2 k).combinational.isExtension_glitchExt _)
    ((addGadget 2 k).combinational.isInputMap_inputSrc _) ((robustA2B k).isInputMap_inputSrc _)

/-- One extended probe is independent of the two encoded operands. -/
theorem registeredAdder_isRobustProbingSecure (k : ℕ) :
    IsRobustProbingSecure (registeredAdder k) (registeredAdderExt k) (xorEncoding 2 k) 1 :=
  (registeredAdder_isRobustPINI k 1).isRobustProbingSecure (xorEncoding_isPrivate 1 k)

/-- Size, register count and random words summed over the four actual circuits. -/
def registeredAdderCost (k : ℕ) : ℕ × ℕ × ℕ :=
  (2 * (robustB2A k).size + (addGadget 2 k).size + (robustA2B k).size,
   2 * (robustB2A k).regCount + (addGadget 2 k).combinational.regCount + (robustA2B k).regCount,
   2 * (robustB2A k).randCount + (addGadget 2 k).randCount + (robustA2B k).randCount)

/-- The adder uses eight words at widths of at least two. The gate count includes registers. -/
theorem registeredAdder_cost (k : ℕ) :
    registeredAdderCost k = if k ≤ 1 then (26,6,4) else (11*k + 30,3*k + 6,8) := by
  have hb := robustB2A_cost k
  have hr : (addGadget 2 k).combinational.regCount = 0 := by
    simp [RegisterCircuit.regCount, MaskedCircuit.combinational]
  have ht : (addGadget 2 k).randCount = 0 := rfl
  rw [registeredAdderCost, hb.1, hb.2.1, hb.2.2.2, addGadget_size, hr, ht]
  split
  · rename_i h
    have ha := robustA2B_cost_small k h
    rw [ha.1, ha.2.1, ha.2.2.2]
  · rename_i h
    have ha := robustA2B_cost k (by omega)
    rw [ha.1, ha.2.1, ha.2.2.2]
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl)

/-- The actual product tape has the cardinality specified by the random word count. -/
theorem registeredAdder_card_rand (k : ℕ) :
    Fintype.card ((((Conv.ofReg (robustB2A k)).Rand × (Conv.ofReg (robustB2A k)).Rand) ×
      (Fin (addGadget 2 k).randCount → BitVec k)) × (Conv.ofReg (robustA2B k)).Rand) =
      (2 ^ k) ^ (registeredAdderCost k).2.2 := by
  have hb := Conv.ofReg_randOk (robustB2A k)
  have ha := Conv.ofReg_randOk (robustA2B k)
  unfold Conv.RandOk at hb ha
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hb, ha, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]
  simp only [registeredAdderCost, two_mul, pow_add]

end Masking.PINIMixed
