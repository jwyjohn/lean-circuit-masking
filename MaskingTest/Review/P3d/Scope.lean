/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.JointMin

/-!
# Hypotheses of the two-share bounds

The zero-order cost witnesses decode the input and return a zero second
share. The exchange example checks both identities with a larger left view.
The last theorem compares the two register counts in `regCount_mem_a2b`.
-/

namespace MaskingTest.Review.P3d
open Masking Masking.PINIMixed Cslib.Circuits

private def plain (k : ℕ) (a : Bool) : RegConversion k :=
  MaskedCircuit.withRegs {
    size := 2
    inputCount := 2
    randCount := 0
    src := fun i => .inl (0,i)
    program :=
      let p : Registered.Prog k 0 1 :=
        if a then .gate .empty ⟨.gate .add, fun i => .input i⟩
        else .gate .empty ⟨.gate .xor, fun i => .input i⟩
      p.gate ⟨.gate (.const 0), fun i => i.elim0⟩
    out := fun _ j => some (.gate j) }

#guard decide (Implements ((plain 2 true).toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)
#guard decide (Implements ((plain 2 false).toGadget (regInterp (wordInterp 2)))
  (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) id)

private theorem noProbes {k : ℕ} (c : RegConversion k) :
    IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt 0 := by
  intro P A h
  refine ⟨∅, Nat.zero_le _, ?_⟩
  rw [Finset.card_eq_zero.mp (show P.card = 0 by omega),
    Finset.card_eq_zero.mp (show A.card = 0 by omega),
    Gadget.outWiresAt, Finset.product_empty, Gadget.outWires, Finset.image_empty,
    Finset.empty_union, Finset.biUnion_empty]
  exact simulatable_of_pointwise fun _ _ _ _ => funext fun w => (Finset.notMem_empty _ w.2).elim

/-- At order zero both weighted minima are zero at every width. -/
theorem weighted_zero (k u v w : ℕ) :
    let cost := fun c : RegConversion k => u*c.randCount + v*c.regCount + w*latency c
    IsLeast (registeredCosts k 0 (xorEncoding 2 k) (addEncoding 2 (BitVec k)) cost) 0 ∧
    IsLeast (registeredCosts k 0 (addEncoding 2 (BitVec k)) (xorEncoding 2 k) cost) 0 := by
  have hc (a : Bool) : (plain k a).regCount = 0 ∧ latency (plain k a) = 0 := by
    cases a <;> exact ⟨rfl, rfl⟩
  constructor
  · refine ⟨⟨plain k false, fun _ _ => rfl, rfl, ?_, noProbes _, ?_⟩, fun _ _ => Nat.zero_le _⟩
    · intro x ρ i
      rw [Subsingleton.elim i 0]
      simp only [xorEncoding,addEncoding,Fin.sum_univ_two,xorSum_two]
      change (x 0 0 ^^^ x 0 1) + 0 = _
      exact add_zero _
    · simp [(hc false).1,(hc false).2,show (plain k false).randCount = 0 from rfl]
  · refine ⟨⟨plain k true, fun _ _ => rfl, rfl, ?_, noProbes _, ?_⟩, fun _ _ => Nat.zero_le _⟩
    · intro x ρ i
      rw [Subsingleton.elim i 0]
      simp only [xorEncoding,addEncoding,Fin.sum_univ_two,xorSum_two]
      change (x 0 0 + x 0 1) ^^^ 0 = _
      exact BitVec.xor_zero
    · simp [(hc true).1,(hc true).2,show (plain k true).randCount = 0 from rfl]

example (k : ℕ) :
    let S := fun (_ _ p : BitVec k) => p
    let R := fun (_ _ _ : BitVec k) => (0 : BitVec k)
    let L := fun (x _p b r : BitVec k) => x ^^^ (b ^^^ r)
    let M := fun (x _p b r : BitVec k) => x + (b ^^^ r)
    (∀ x r, Function.Injective (S x r)) ∧
      ∀ x y r p, L x p (y ^^^ r) r + R y r (S x r p) = x ^^^ y ∧
        M x p (y ^^^ r) r ^^^ R y r (S x r p) = x + y := by
  exact ⟨fun _ _ => Function.injective_id, fun _ _ _ _ => by simp [BitVec.xor_assoc]⟩

#guard [2,3,4,65,66,83,84,85,129,130].all fun k =>
  let a := (robustRecA2B 2 k).regCount
  let b := (robustA2B k).regCount
  (a < b) == decide (85 ≤ k) && (a == b) == (k == 84)

/-- The two witnesses of the register upper bound tie exactly at width 84. -/
theorem register_choice (k : ℕ) (hk : 2 ≤ k) :
    let a := (robustRecA2B 2 k).regCount
    let b := (robustA2B k).regCount
    (a < b ↔ 85 ≤ k) ∧ (a = b ↔ k = 84) ∧ (b < a ↔ k ≤ 83) := by
  have e := (robustRecA2B_pow 1 k).2.1
  change (robustRecA2B 2 k).regCount = 8*ksRounds k*4 + 2*ksRounds k*2 at e
  dsimp only
  rw [e, (robustA2B_cost k hk).2.1]
  generalize hj : ksRounds k = j
  by_cases h : 8 ≤ j
  · have := width_large_rounds k j hj h
    omega
  have hi := (prefix_interval k j).mp hj
  interval_cases j <;> norm_num at hi <;> omega

end MaskingTest.Review.P3d
