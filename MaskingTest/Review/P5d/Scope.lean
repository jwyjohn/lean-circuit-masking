/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RoundTrips
import Masking.Explore.PINIModQ.Small
import Masking.Tools.FastCheck.Decide

namespace MaskingTest.Review.P5d
open Masking Masking.PINIModQ

private def one : Gadget (Fin 1) (Fin 1) 1 1 (BitVec 2) Unit Unit where
  wire _ x _ := if (x 0 0).toNat < 3 then x 0 0 else 1
  out _ _ := ()

private theorem preserves (x : Fin 1 → Fin 1 → BitVec 2) (r : Unit) (i : Fin 1)
    (h : (x 0 0).toNat < 3) : one.output x r i = x 0 := by
  funext j
  rw [Subsingleton.elim j 0]
  exact ite_eq_left h

/-- A fitting modulus still requires canonical arithmetic inputs. -/
example : RoundTrips 3 one one ∧
    let x := fun (_ _ : Fin 1) => 3#2
    (residueEncoding 1 2 3).decode (one.output x () 0) ≠
      (residueEncoding 1 2 3).decode (x 0) := by
  have h : IsSNI one (1-1) := isSNI_zero _
  refine ⟨⟨?_,?_,⟨h,h⟩,fun t => ⟨h.isPINI_each_order t,h.isPINI_each_order t⟩,
    fun _ => ⟨h.isProbingSecure (xorEncoding_isPrivate 0 2),?_⟩⟩,?_⟩
  · intro x r i hx
    rw [preserves x r i (by simpa [xorSum_succ] using hx)]
  · intro x r i hx
    rw [preserves x r i (hx 0)]
    exact ⟨hx,rfl⟩
  · intro P hp s t v
    have e : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst P
    simp [count,show ∀ a : Unit, a = () from fun _ => rfl,funext_iff, Nat.mul_comm]
  · decide

example : Rail.payload 2 3 (fun _ => ![2,0]) false = 2#2 ∧
    Rail.cut (Rail.payload 2 3 (fun _ => ![2,0]) false) = 0 := by decide

#guard !(fastIsSNI (smallA2BQ 1 2) 1)
#guard fastIsPINI (smallA2BQ 1 2) 1

end MaskingTest.Review.P5d
