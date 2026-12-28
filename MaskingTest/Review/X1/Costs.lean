/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# X1. Gate symbols, width and conversion costs
-/

namespace MaskingTest.Review.X1

open Masking

/-- The Boolean tag charges subtraction even where subtraction equals XOR. -/
theorem one_bit_sub :
    (∀ a b : BitVec 1, a - b = a ^^^ b) ∧
    (WordOp.sub : WordOp 1).IsXorAffine = false ∧
    (goubinB2A 1).xorNonlinearCount = 2 := by
  exact ⟨by decide, rfl, goubinB2A_xorNonlinearCount 1⟩

/-- The arithmetic tag charges the affine map that subtracts from all ones. -/
theorem complement_tag (k : ℕ) :
    (∀ x : BitVec k, ~~~x = BitVec.allOnes k - x) ∧
    (WordOp.not : WordOp k).IsAddAffine = false :=
  ⟨not_eq_allOnes_sub, rfl⟩

/-- Repeating an affine offset on both shares cancels it in Boolean decoding. -/
theorem offset_twice :
    xorSum (fun _ : Fin 2 => ~~~(0 : BitVec 1)) ≠
      ~~~(xorSum (fun _ : Fin 2 => (0 : BitVec 1))) := by
  decide

/-- A redundant gate computes the identity. -/
private def selfAnd : MaskedCircuit boolSignature (Fin 1) (Fin 1) 1 1 :=
  MaskedCircuit.build 1 1 1 1 0 do
    let a ← Bit.and 0 0
    pure [[a]]

/-- The same identity by direct wiring. -/
private def direct : MaskedCircuit boolSignature (Fin 1) (Fin 1) 1 1 :=
  MaskedCircuit.build 1 1 1 1 0 (pure [[0]])

/-- An AND count depends on the choice of circuit for a function. -/
theorem and_charge :
    selfAnd.andCount = 1 ∧ direct.andCount = 0 ∧
    ∀ x, (selfAnd.toGadget boolInterp).output x Fin.elim0 0 0 =
      (direct.toGadget boolInterp).output x Fin.elim0 0 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  change (x 0 0 && x 0 0) = x 0 0
  simp

-- The A2B loop has zero iterations at both widths.
#guard (goubinA2B 0).size = 10 ∧ (goubinA2B 1).size = 10

/-- Two shares give equal randomness and different operation counts. -/
theorem conversion_base :
    bczRand 2 = 2 ∧ coronRand 2 = 2 ∧ bczOps 2 = 15 ∧ coronOps 2 = 11 ∧
    bczGates 2 = 11 ∧ (bczB2A 2 8).size = 12 ∧ (bczB2A 1 8).size = 2 ∧
    bczOps 1 = 1 := by
  rw [bczB2A_size, bczB2A_size]
  decide

/-- Charging every BCZ gate and random input still leaves a gap at each recursive call. -/
theorem bcz_gap_step (n : ℕ) :
    bczGates (n + 2) + bczRand (n + 2) + (if (n + 2) % 2 = 0 then 2 else 3) =
      2 * (bczGates (n + 1) + bczRand (n + 1)) + 6 * (n + 2) + 1 := by
  rw [bczGates, bczRand]
  split <;> omega

/-- For at least two shares the gap also covers the outer constant gate. -/
theorem bcz_charged_lt (n k : ℕ) (hn : 2 ≤ n) :
    (bczB2A n k).size + (bczB2A n k).randCount < bczOps n := by
  rw [bczB2A_size, bczB2A_randCount]
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    cases n with
    | zero => omega
    | succ n =>
      change bczGates (n + 2) + 1 + bczRand (n + 2) < bczOps (n + 2)
      rw [bczOps]
      have h := bcz_gap_step n
      split at h <;> omega

end MaskingTest.Review.X1
