/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Security properties of individual components
-/

namespace MaskingTest.Review.X2

open Masking

example (k : ℕ) : IsSNI ((iswMul 2 k).toGadget (wordInterp k)) 1 :=
  iswMul_isSNI 2 k

example (k t : ℕ) : IsNI ((xorGadget 2 k).toGadget (wordInterp k)) t :=
  xorGadget_isNI 2 k t

private def copies (V : Type) (n : ℕ) :=
  (Gadget.wiring Unit n V).comapOutputs (fun _ : Fin 2 => ())

example (V : Type) [DecidableEq V] (n t : ℕ) : IsPINI (copies V n) t :=
  (isPINI_wiring t).comapOutputs _

private def reindex {n : ℕ} (V : Type) (p : Fin n → Fin n) :
    Gadget Unit Unit n n V Unit (Fin n) where
  wire j x _ := x () j
  out _ j := p j

example {n : ℕ} (V : Type) [DecidableEq V] (p : Fin n → Fin n) (t : ℕ) :
    IsNI (reindex V p) t := by
  intro P _
  exact ⟨fun _ => P, fun _ => le_rfl, simulatable_of_pointwise
    (fun _ _ h _ => funext fun w => h () w.val w.property)⟩

example (k : ℕ) (p : Equiv.Perm (Fin 2)) :
    Implements (reindex (BitVec k) p) (xorEncoding 2 k) (xorEncoding 2 k) id :=
  fun x _ _ => xorSum_comp_equiv (x ()) p

private def parity : Gadget (Fin 2) (Fin 1) 2 1 Bool Unit Unit where
  wire _ x _ := x 0 0 ^^ x 1 0 ^^ x 1 1
  out _ _ := ()

#guard decide (IsProbingSecure parity (boolEncoding 2) 1)

end MaskingTest.Review.X2
