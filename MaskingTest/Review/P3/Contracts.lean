/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisteredAdder
import Masking.Explore.PINIMixed.RegisteredSmall

/-! # Boundary conditions for the registered conversions and their composition -/

open Masking Masking.PINIMixed Masking.PINIMixed.Registered

namespace MaskingTest.Review.P3

example : (3#3 ^^^ 1#3 ^^^ goubinU 3#3 1#3 1) = 0 ∧ 3#3 + 1#3 = 4 := by decide

example : ∀ x y γ : BitVec 1, (x - γ) ^^^ (x ^^^ γ) = 0 ∧
    ((x ^^^ γ) ^^^ y) - y = x ^^^ γ := by decide

private theorem highBit (k m : ℕ) :
    (goubinU (BitVec.allOnes k) 1#k m).getLsbD (m + 1) = false := by
  induction m with
  | zero => simp [goubinU]
  | succ m ih =>
    rw [goubinU, BitVec.getLsbD_shiftLeft]
    simp [ih]

/-- The sum formula holds for all operands exactly when the carry has enough steps. -/
theorem sum_iff (k m : ℕ) :
    (∀ x y : BitVec k, x + y = x ^^^ y ^^^ goubinU x y m) ↔ k ≤ m + 1 := by
  refine ⟨fun h => ?_, fun hk x y => add_eq_xor_goubinU x y m hk⟩
  by_contra! hk
  have e := congrArg (fun w : BitVec k => w.getLsbD (m + 1)) (h (BitVec.allOnes k) 1#k)
  have hz : BitVec.allOnes k + 1#k = 0 := by
    rw [← BitVec.neg_one_eq_allOnes, neg_add_cancel]
  simp only [hz, BitVec.getLsbD_xor, highBit] at e
  simp [hk] at e

/-- The design with parameter m completes m + 1 carry steps. -/
theorem design_implements_iff (k m : ℕ) :
    Implements ((A2B.design k m).circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) ↔ k ≤ m + 2 := by
  constructor
  · intro h
    apply (sum_iff k (m + 1)).mp
    intro a b
    let x : Fin 1 → Fin 2 → BitVec k := fun _ => ![a,b]
    let ρ : Fin 4 → BitVec k := fun _ => 0
    have e := h x ρ 0
    rw [(A2B.design k m).output x ρ] at e
    dsimp [x, ρ] at e
    simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, A2B.yMask, A2B.z] at e
    rw [← e]
    ac_rfl
  · intro hk x ρ i
    change Fin 4 → BitVec k at ρ
    rw [Subsingleton.elim i 0, (A2B.design k m).output]
    simp only [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, A2B.yMask, A2B.z]
    rw [(sum_iff k (m + 1)).mpr hk]
    calc
      _ = (x 0 0 ^^^ x 0 1 ^^^ goubinU (x 0 0) (x 0 1) (m + 1)) ^^^ (ρ 0 ^^^ ρ 0) := by
        ac_rfl
      _ = _ := by simp

/-- The explicit composition determines the original wire from each extended probe. -/
theorem adder_extension (k : ℕ) :
    (registeredAdder k).IsExtension (registeredAdderExt k) := by
  have hb := (robustB2A k).isExtension_glitchExt (regInterp (wordInterp k))
  have hs := (addGadget 2 k).combinational.isExtension_glitchExt (wordInterp k)
  have ha := (robustA2B k).isExtension_glitchExt (regInterp (wordInterp k))
  exact ha.comp (hs.comp (hb.par hb) ((addGadget 2 k).combinational.isInputMap_inputSrc _))
    ((robustA2B k).isInputMap_inputSrc _)

example (k : ℕ) : (registeredAdder k).IsInputMap (fun _ => none) := by
  simp [Gadget.IsInputMap]

-- The first input of the last cell traces through the sum to both first-stage circuits.
#guard
  let cone := registeredAdderExt 2 (.inr (some (.input (0 : Fin 6))))
  let branches := cone.image fun
    | .inl (.inl (.inl _)) => 0
    | .inl (.inl (.inr _)) => 1
    | _ => 2
  cone.card == 4 && branches == {0, 1}

example (k : ℕ) : latency (allReg (robustB2A k).toMaskedCircuit) = 2 ∧
    (allReg (robustB2A k).toMaskedCircuit).regCount = 12 :=
  ⟨(robustB2A_cost k).2.2.1, (regCount_allReg _).trans (robustB2A_cost k).1⟩

end MaskingTest.Review.P3
