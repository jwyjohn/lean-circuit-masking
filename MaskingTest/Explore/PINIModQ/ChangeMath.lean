/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredA2B

/-! Small source and target rings. -/

namespace MaskingTest.Explore.PINIModQ.ChangeMath
open Masking Masking.PINIModQ Masking.PINIMixed.Pipeline

private def test (m p q : ℕ) : Bool :=
  ((List.range q).any fun a =>
    decide (q ∣ a*p) && decide (q ∣ (q+1-a)*m)) == decide (q ∣ p*m)

#guard [2,4,8,16,32].all fun m => (List.range (m-1)).all fun i =>
  (List.range (m-1)).all fun j => test m (i+2) (j+2)

#guard ∀ x y : Fin 3, ∀ a b : Fin 8, (a.val+b.val)%8 = (x.val+y.val)%3 →
  (4*x.val+3*a.val+4*y.val+3*b.val)%6 = (x.val+y.val)%3

example : ¬ 3 ∣ 2^2 := by decide

example (t : ℕ) : IsRobustPINI
    ((Box.delay 2 2 (0 : Fin 1) 0).stage.circuit.toGadget (regInterp (wordInterp 2)))
    (Box.delay 2 2 (0 : Fin 1) 0).stage.circuit.glitchExt t :=
  (Box.delay 2 2 (0 : Fin 1) 0).stage.secure t

end MaskingTest.Explore.PINIModQ.ChangeMath
