/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# X1. Kernel reduction and compiled evaluation of finite instances
-/

namespace MaskingTest.Review.X1

open Masking

/-- A single observable Boolean on a three-coordinate product. -/
private def parity : Gadget Unit Unit 3 0 Bool Unit Unit where
  wire _ x _ := x () 0 ^^ x () 1
  out _ j := Fin.elim0 j

/-- A permutation of two output indices. -/
private def swap : Gadget Unit Unit 2 2 Bool Unit (Fin 2) where
  wire j x _ := x () j
  out _ j := if j = 0 then 1 else 0

/-- One constant wire with a single output position. -/
private def fixed : Gadget Unit Unit 1 1 Bool Unit Unit where
  wire _ _ _ := false
  out _ _ := ()

/-- The only wire can use two coordinates under a fixed budget of two. -/
theorem fixed_budget :
    ∀ P : Finset Unit, P.card ≤ 2 →
      ∃ S : Unit → Finset (Fin 3), (∀ i, (S i).card ≤ 2) ∧ Simulatable (parity.obs P) S := by
  intro P _
  refine ⟨fun _ => {0, 1}, by decide, simulatable_of_pointwise ?_⟩
  intro x y h r
  funext w
  exact congrArg₂ Bool.xor (h () 0 (by simp)) (h () 1 (by simp))

/-- Kernel reduction on examples with nonempty finite spaces. -/
theorem decisions :
    IsNI fixed 1 ∧ IsSNI fixed 1 ∧ IsPINI fixed 1 ∧
    IsProbingSecure fixed (boolEncoding 1) 1 ∧
    Implements fixed (boolEncoding 1) (boolEncoding 1) (fun _ _ => false) := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

/-- Point masses and balanced samples exercise both results of the count comparisons. -/
theorem finite_counts :
    count (fun b : Bool => b) true = 1 ∧ IsUniform (fun b : Bool => b) ∧
    ¬ IsUniform (fun _ : Bool => false) ∧
    SameDist (fun _ : Unit => false) (fun _ : Bool => false) ∧
    ¬ SameDist (fun _ : Unit => false) (fun b : Bool => b) := by
  decide

#guard decide ((boolEncoding 2).IsPrivate 1)
#guard !decide ((boolEncoding 2).IsPrivate 2)
#guard decide (Simulatable (parity.wire ()) (fun _ => {0, 1}))
#guard !decide (Simulatable (parity.wire ()) (fun _ => {0}))
#guard decide (IsNI swap 1)
#guard !decide (IsNI parity 2)
#guard decide (IsSNI fixed 1)
#guard !decide (IsSNI (Gadget.wiring.{0, 0, 0} Unit 1 Bool) 1)
#guard decide (IsPINI (Gadget.wiring.{0, 0, 0} Unit 2 Bool) 1)
#guard !decide (IsPINI swap 1)
#guard decide (IsProbingSecure (Gadget.wiring.{0, 0, 0} Unit 2 Bool) (boolEncoding 2) 1)
#guard !decide (IsProbingSecure (Gadget.wiring.{0, 0, 0} Unit 2 Bool) (boolEncoding 2) 2)
#guard decide (Implements fixed (boolEncoding 1) (boolEncoding 1) (fun _ _ => false))
#guard !decide (Implements fixed (boolEncoding 1) (boolEncoding 1) id)

end MaskingTest.Review.X1
