/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# X1. Layout, builder checks and boundary parameters
-/

namespace MaskingTest.Review.X1

open Masking

/-- A complete layout makes every share observable. -/
theorem visible_shares {ι κ V : Type} {m n : ℕ} [Inhabited V]
    {σ : Cslib.Circuits.Signature.{0}} (c : MaskedCircuit σ ι κ m n)
    (I : Cslib.Circuits.Interpretation σ V) (hc : c.Complete) :
    ∀ i j, ∃ w, ∀ x r, (c.toGadget I).wire w x r = x i j := by
  intro i j
  obtain ⟨a, ha⟩ := hc (.inl (i, j))
  exact ⟨some (.input a), fun x r => c.toGadget_wire_input_share I x r a (i, j) ha⟩

/-- The two output positions refer to the sole random input. -/
private def randomPair : MaskedCircuit boolSignature Unit Unit 1 2 where
  inputCount := 1
  randCount := 1
  size := 0
  program := .empty
  src _ := .inr 0
  out _ _ := some (.input 0)

/-- A valid output layout may omit every input share. -/
theorem missing_input : randomPair.WellFormed ∧ ¬ randomPair.Complete ∧
    IsProbingSecureImpl boolInterp (boolEncoding 1) (boolEncoding 2)
      (fun _ _ => false) 1 randomPair := by
  have hw : randomPair.WellFormed := fun _ _ => rfl
  refine ⟨hw, ?_, hw, ?_, ?_⟩
  · intro h
    obtain ⟨_, ha⟩ := h (.inl ((), 0))
    cases ha
  · intro _ r _
    change (r (0 : Fin 1) ^^ (r (0 : Fin 1) ^^ false)) = false
    simp
  · decide

/-- The supplied base selects the input share even though the counter advances. -/
private def baseZero : BuildM boolSignature (1 * 1 + 1) (List (List WireId)) := do
  let a ← freshRand 0
  pure [[a]]

/-- The counter check can pass even when the output ignores the random port. -/
theorem counter_only :
    MaskedCircuit.buildOk 1 1 1 1 1 baseZero = true ∧
    ∀ (x : Fin 1 → Fin 1 → Bool) (r : Fin 1 → Bool),
      ((MaskedCircuit.build 1 1 1 1 1 baseZero).toGadget boolInterp).output x r 0 0 =
        x 0 0 := by
  exact ⟨rfl, fun _ _ => rfl⟩

/-- The returned identifier is one past the only input. -/
private def outside : BuildM boolSignature (1 * 1 + 0) (List (List WireId)) :=
  pure [[1]]

/-- Output validation belongs to the final check. The program has no gates. -/
theorem output_check :
    outside.run'.2.ok = true ∧ MaskedCircuit.buildOk 1 1 1 1 0 outside = false ∧
    (MaskedCircuit.build 1 1 1 1 0 outside).out 0 0 = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- No output gate is needed to return a share twice. -/
private def repeated : MaskedCircuit boolSignature (Fin 1) (Fin 1) 1 2 :=
  MaskedCircuit.build 1 1 2 1 0 (pure [[0, 0]])

/-- Correct decoding permits a fixed output tuple for a fixed input. -/
theorem decoding_only :
    Implements (repeated.toGadget boolInterp) (boolEncoding 1) (boolEncoding 2)
      (fun _ _ => false) ∧
    (∀ r, (repeated.toGadget boolInterp).output (fun _ _ => false) r 0 0 = false) ∧
    (boolEncoding 2).decode (fun _ => true) = false := by
  refine ⟨?_, fun _ => rfl, rfl⟩
  intro x _ k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change (x 0 0 ^^ (x 0 0 ^^ false)) = false
  simp

/-- Zero-bit words give a unique observation at every order. -/
theorem zero_width_sni {ι κ R W : Type} [Fintype R] [DecidableEq W] {m n : ℕ}
    (G : Gadget ι κ m n (BitVec 0) R W) (t : ℕ) : IsSNI G t := by
  intro P O _
  refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise ?_⟩
  intro _ _ _ _
  funext w
  exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim

/-- The public three-share refresh theorem needs its positive width hypothesis. -/
theorem refresh_zero_width :
    IsSNI ((refreshMasks 3 0).toGadget (wordInterp 0)) 2 :=
  zero_width_sni _ _

-- At two shares the usual budget is one.
#guard decide (IsSNI ((refreshMasks 2 1).toGadget (wordInterp 1)) 1)

/-- At one bit each Goubin B2A output is exactly the corresponding input. -/
theorem one_bit_output (x : Fin 1 → Fin 2 → BitVec 1) (r : Fin 1 → BitVec 1) :
    ((goubinB2A 1).toGadget (wordInterp 1)).output x r 0 = x 0 := by
  rw [goubinB2A_output]
  have cancel : ∀ a b : BitVec 1, (a ^^^ b) - b = a := by decide
  rw [cancel]
  funext j
  fin_cases j <;> rfl

/-- The general budget permits a request for n individual inputs at equality. -/
theorem boundary_request :
    BCZ.Budget 2 0 2 (some ({0, 1} : Finset (Fin 3))) ∧
    BCZ.Budget 2 0 2 (none : BCZ.Request 3) := by
  unfold BCZ.Budget
  decide

end MaskingTest.Review.X1
